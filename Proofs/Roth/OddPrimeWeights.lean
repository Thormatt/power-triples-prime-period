module

public import Proofs.Roth.OddPrimeTile

/-! Two-color edge counts on a cycle, and the weight bounds from a pair of reflected sets. -/
@[expose] public section
namespace PowerPatterns
open Finset

variable {p : ℕ} [NeZero p]

def cycleMass (c : ZMod p → Bool) (b : Bool) : ℤ :=
  ∑ x, if c x = b then 1 else 0

def cycleEdges (c : ZMod p → Bool) (b : Bool) : ℤ :=
  ∑ x, if c x = b ∧ c (x+1) = b then 1 else 0

theorem cycle_mass_sum (c : ZMod p → Bool) : cycleMass c true + cycleMass c false = p := by
  unfold cycleMass
  rw [← sum_add_distrib]
  trans ∑ _x : ZMod p, (1:ℤ)
  · apply sum_congr rfl
    intro x _
    cases c x <;> decide
  · simp [ZMod.card]

theorem cycle_edge_balance (c : ZMod p → Bool) :
    cycleEdges c true - cycleEdges c false = cycleMass c true - cycleMass c false := by
  let s (x : ZMod p) : ℤ := (if c x = true then 1 else 0) - (if c x = false then 1 else 0)
  have h : ∀ x : ZMod p,
      2 * ((if c x = true ∧ c (x+1) = true then (1:ℤ) else 0) -
        (if c x = false ∧ c (x+1) = false then 1 else 0)) = s x + s (x+1) := by
    intro x
    dsimp [s]
    cases c x <;> cases c (x+1) <;> decide
  have he := sum_congr (s₁ := (univ:Finset (ZMod p))) rfl (fun x _ ↦ h x)
  have hs : (∑ x, s (x+1)) = ∑ x, s x := Equiv.sum_comp (Equiv.addRight 1) s
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, hs] at he
  have hmass : (∑ x, s x) = cycleMass c true - cycleMass c false := by
    simp only [s, cycleMass, sum_sub_distrib]
  rw [hmass] at he
  unfold cycleEdges
  linarith

theorem cycle_edges_card (c : ZMod p → Bool) :
    cycleEdges c true + cycleEdges c false =
      ((univ.filter fun x : ZMod p ↦ c x = c (x+1)).card : ℤ) := by
  unfold cycleEdges
  rw [← sum_add_distrib]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_congr rfl
  intro x _
  cases c x <;> cases c (x+1) <;> decide

theorem cycle_edges_nonneg (c : ZMod p → Bool) (b : Bool) : 0 ≤ cycleEdges c b := by
  apply sum_nonneg
  intro x _
  split <;> decide

theorem cycle_edge_cases (c : ZMod p → Bool) (h4 : p%4=3) :
    (∃! x, c x = c (x+1)) ∨ 3 ≤ cycleEdges c true + cycleEdges c false := by
  by_cases h : 3 ≤ cycleEdges c true + cycleEdges c false
  · exact Or.inr h
  left
  have hsum := cycle_mass_sum c
  have hbal := cycle_edge_balance c
  have hc := cycle_edges_card c
  let S := univ.filter (fun x : ZMod p ↦ c x = c (x+1))
  have hone : S.card = 1 := by dsimp [S]; omega
  simpa [S] using card_eq_one_iff_existsUnique.mp hone

def cycleWeight (S : Finset (ZMod p)) (c : ZMod p → Bool) (x : ZMod p) : ℤ :=
  ∑ r ∈ S, ((if c (x+r) = c x then 1 else 0) + (if c (x+1-r) = c x then 1 else 0))

def reflectedOverlap (S : Finset (ZMod p)) : Finset (ZMod p) :=
  S.filter (fun z ↦ 1-z ∈ S)

/-- Each hit has one or two representations, except at displacements absent from both sets. -/
theorem cycle_weight_bounds (S : Finset (ZMod p)) (c : ZMod p → Bool) (x : ZMod p) :
    cycleMass c (c x) + 2*(S.card : ℤ) - p - (reflectedOverlap S).card ≤ cycleWeight S c x ∧
      cycleWeight S c x ≤ cycleMass c (c x) + (reflectedOverlap S).card := by
  let t (z : ZMod p) : ℤ := if c (x+z) = c x then 1 else 0
  let a (z : ZMod p) : ℤ := if z ∈ S then 1 else 0
  let b (z : ZMod p) : ℤ := if 1-z ∈ S then 1 else 0
  let both (z : ZMod p) : ℤ := if z ∈ S ∧ 1-z ∈ S then 1 else 0
  let flip : ZMod p ≃ ZMod p := ⟨fun z ↦ 1-z, fun z ↦ 1-z, by intro z; exact sub_sub_cancel 1 z, by intro z; exact sub_sub_cancel 1 z⟩
  have hmass : (∑ z, t z) = cycleMass c (c x) :=
    Equiv.sum_comp (Equiv.addLeft x) (fun v ↦ if c v = c x then (1:ℤ) else 0)
  have ha : (∑ z, a z) = S.card := by simp [a]
  have hb : (∑ z, b z) = S.card := (flip.sum_comp a).trans ha
  have hd : (∑ z, both z) = (reflectedOverlap S).card := by
    simp [both, reflectedOverlap]
    congr 1
    ext z
    simp
  have hw : cycleWeight S c x = ∑ z, (a z + b z) * t z := by
    have hback := flip.sum_comp (fun z ↦ b z * t z)
    change (∑ z, b (1-z) * t (1-z)) = _ at hback
    simp only [b, sub_sub_cancel] at hback
    simp only [add_mul, sum_add_distrib]
    unfold cycleWeight
    rw [sum_add_distrib, ← hback]
    have hsel (f : ZMod p → ℤ) :
        (∑ z, (if z ∈ S then (1:ℤ) else 0) * f z) = ∑ z ∈ S, f z := by
      simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
      simp
    rw [show (∑ z, a z * t z) = ∑ z ∈ S, t z from hsel t, hsel (fun z ↦ t (1-z))]
    simp [t, add_sub_assoc]
  have hlow (z : ZMod p) : t z + a z + b z - 1 - both z ≤ (a z + b z) * t z := by
    by_cases ha : z ∈ S <;> by_cases hb : 1-z ∈ S <;> by_cases ht : c (x+z) = c x <;>
      simp [a,b,t,both,ha,hb,ht]
  have hhigh (z : ZMod p) : (a z + b z) * t z ≤ t z + both z := by
    by_cases ha : z ∈ S <;> by_cases hb : 1-z ∈ S <;> by_cases ht : c (x+z) = c x <;>
      simp [a,b,t,both,ha,hb,ht]
  rw [hw]
  constructor
  · have h := sum_le_sum (s := univ) (fun z _ ↦ hlow z)
    simp only [sum_add_distrib, sum_sub_distrib, hmass, ha, hb, hd, sum_const, card_univ,
      ZMod.card, nsmul_eq_mul, mul_one] at h
    linarith
  · simpa only [sum_add_distrib, hmass, hd] using sum_le_sum (s := univ) (fun z _ ↦ hhigh z)
end PowerPatterns

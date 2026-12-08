module

public import Proofs.Roth.OneModFourCharacter
public import Proofs.Roth.OddPrimeEdges
public import Proofs.Roth.OddPrimeWeights

/-! The direct replacement for N3's reflected-residue weights uses nonsquares
shifted by one. The two exceptional displacements 0 and 1 are included. -/

@[expose] public section
namespace PowerPatterns
open Finset

private def indicator (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

/-- Third-vertex multiplicity relative to the first vertex of an agreeing edge. -/
def oneModFourWeight {p : ℕ} [Fact p.Prime] (z : ZMod p) : ℤ :=
  (if quadraticChar (ZMod p) z = 1 then 1 else 0) +
    (if quadraticChar (ZMod p) (z-1) = -1 then 1 else 0)

/-- Edge form of the count, before expanding into pair agreements. -/
theorem one_mod_four_edge_count (p : ℕ) [Fact p.Prime] (h4 : p%4=1) (c : ZMod p → Bool) :
    periodHits p (monoCell p (p/2) (periodColour p c)) = (p:ℤ) +
      ∑ x : ZMod p, ∑ z : ZMod p, oneModFourWeight z *
        (if c x = c (x+1) ∧ c x = c (x+z) then 1 else 0) := by
  let χ := quadraticChar (ZMod p)
  let P (d : ZMod p) := indicator (χ d=1)
  let N (d : ZMod p) := indicator (χ d= -1)
  let A (z : ZMod p) := ∑ x, indicator (c x=c (x+1) ∧ c x=c (x+z))
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hp := (Fact.out : p.Prime).one_lt
  have row (d : ZMod p) : (∑ x, if c x=c (x+d) ∧ c x=c (x+d^(p/2)) then (1:ℤ) else 0) =
      (if d=0 then (p:ℤ) else 0) + P d * A d + N d * A (d+1) := by
    by_cases hd : d=0
    · subst d; simp [P, N, χ, indicator, zero_pow (show p/2≠0 by omega), ZMod.card]
    have euler : (χ d : ZMod p) = d^(p/2) := by
      simpa only [ZMod.card] using quadraticChar_eq_pow_of_char_ne_two' hchar d
    rcases quadraticChar_dichotomy (F:=ZMod p) hd with h|h <;> change χ d = _ at h
    · simp [P, N, hd, h, A, ← euler, indicator, and_comm]
    · simp only [P, N, hd, ite_false, h, ← euler, Int.cast_neg, Int.cast_one, indicator]
      simp only [show (-1:ℤ) ≠ 1 by decide, ite_false, ite_true, zero_mul, one_mul, zero_add]
      rw [← Equiv.sum_comp (Equiv.addRight 1)
        (fun x ↦ if c x=c (x+d) ∧ c x=c (x + -1) then (1:ℤ) else 0)]
      apply sum_congr rfl
      intro x _
      change (if c (x+1)=c (x+1+d) ∧ c (x+1)=c (x+1 + -1) then (1:ℤ) else 0) = _
      simp only [add_neg_cancel_right, show x+1+d=x+(d+1) by abel]
      unfold indicator
      by_cases he : c x=c (x+1)
      · simp [he]
      · simp [he, Ne.symm he]
  have back := Equiv.sum_comp (Equiv.addRight (-1 : ZMod p)) (fun d ↦ N d * A (d+1))
  simp only [Equiv.coe_addRight, ← sub_eq_add_neg] at back
  simp only [sub_add_cancel] at back
  rw [prime_period_as_sum]
  simp_rw [row]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [← back, add_assoc, ← sum_add_distrib, sum_comm (f := fun x z ↦ oneModFourWeight z * _)]
  congr 1
  apply sum_congr rfl
  intro z _
  change P z * A z + N (z-1) * A z = _
  rw [← add_mul, ← mul_sum]
  rfl

/-- Exactly (p−1)/4 displacements carry two hits and (p+3)/4 carry zero. -/
theorem one_mod_four_weight_counts (p : ℕ) [Fact p.Prime] (h4 : p%4=1) :
    4*(univ.filter (fun z : ZMod p ↦ oneModFourWeight z = 2)).card+1=p ∧
    4*(univ.filter (fun z : ZMod p ↦ oneModFourWeight z = 0)).card=p+3 := by
  let χ := quadraticChar (ZMod p)
  let P (d : ZMod p) := indicator (χ d=1)
  let N (d : ZMod p) := indicator (χ d= -1)
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have total : ∑ d, χ d = 0 := quadraticChar_sum_zero hchar
  have split (d : ZMod p) : P d+N d = 1-indicator (d=0) ∧ P d-N d=χ d := by
    by_cases hd : d=0
    · subst d; simp [P,N,χ,indicator]
    rcases quadraticChar_dichotomy (F:=ZMod p) hd with h|h <;> change χ d = _ at h <;>
      simp [P,N,h,hd,indicator]
  have cover := sum_congr (s₁ := univ) rfl (fun d _ ↦ (split d).1)
  have balance := sum_congr (s₁ := univ) rfl (fun d _ ↦ (split d).2)
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, indicator, sum_ite_eq', mem_univ, ite_true] at cover
  rw [sum_sub_distrib, total] at balance
  have overlap := one_mod_four_paley_overlap p h4 1 one_ne_zero
  simp only [map_one, mul_one] at overlap
  have part (z : ZMod p) : P z = indicator (oneModFourWeight z=2) +
      indicator (χ z=1 ∧ χ (z-1)=1) + indicator (z=1) := by
    by_cases hz : z=1
    · subst z; simp [P,χ,oneModFourWeight,indicator]
    have hd : z-1≠0 := sub_ne_zero.mpr hz
    rcases quadraticChar_dichotomy (F:=ZMod p) hd with h|h <;> change χ (z-1)=_ at h <;>
      by_cases a : χ z=1 <;>
      change indicator (χ z=1) = indicator (indicator (χ z=1)+indicator (χ (z-1)= -1)=2) + _ + _ <;>
      simp [indicator, h, a, hz]
  have missing (z : ZMod p) : indicator (oneModFourWeight z=0) - indicator (oneModFourWeight z=2) =
      1 - (P z + N (z-1)) := by
    change indicator (P z+N (z-1)=0) - indicator (P z+N (z-1)=2) = _
    by_cases a : χ z=1 <;> by_cases b : χ (z-1)= -1 <;> simp [P,N,indicator,a,b]
  have shift : (∑ z, N (z-1)) = ∑ z, N z := by
    simpa only [sub_eq_add_neg, Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (-1 : ZMod p)) N
  have parts := sum_congr (s₁ := univ) rfl (fun z _ ↦ part z)
  have diff := sum_congr (s₁ := univ) rfl (fun z _ ↦ missing z)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, shift] at diff
  simp only [sum_add_distrib, indicator, sum_ite_eq', mem_univ, ite_true] at parts
  simp only [indicator] at diff
  simp only [sum_boole] at diff parts
  change 4 * (((univ.filter fun z : ZMod p ↦ χ z=1 ∧ χ (z-1)=1).card):ℤ) = _ at overlap
  have two : 4*(((univ.filter fun z : ZMod p ↦ oneModFourWeight z=2).card):ℤ)+1=p := by
    linear_combination 2*cover + 2*balance - 4*parts - overlap
  have zero : 4*(((univ.filter fun z : ZMod p ↦ oneModFourWeight z=0).card):ℤ)=(p:ℤ)+3 := by
    linear_combination two + 4*diff - 4*cover
  exact ⟨by exact_mod_cast two, by exact_mod_cast zero⟩

/-- The original mass-per-edge estimate with the new number of missing
displacements. For three or more agreeing edges this suffices for p > 5. -/
theorem one_mod_four_edge_mass_bound (p : ℕ) [Fact p.Prime] (h4 : p%4=1) (c : ZMod p → Bool) :
    (cycleEdges c true + cycleEdges c false)*((p:ℤ)-3) +
      2*(cycleMass c true-cycleMass c false)^2 ≤
        4*(periodHits p (monoCell p (p/2) (periodColour p c)) - (p:ℤ)) := by
  let K : ℤ := (univ.filter (fun z : ZMod p ↦ oneModFourWeight z=0)).card
  have holes : 4*K=(p:ℤ)+3 := by
    dsimp [K]
    exact_mod_cast (one_mod_four_weight_counts p h4).2
  let cost (x : ZMod p) := ∑ z : ZMod p, oneModFourWeight z *
    indicator (c x=c (x+1) ∧ c x=c (x+z))
  have localBound (x : ZMod p) (hx : c x=c (x+1)) : cycleMass c (c x) - K ≤ cost x := by
    let hit (z : ZMod p) := indicator (c (x+z)=c x)
    have mass : (∑ z, hit z) = cycleMass c (c x) :=
      Equiv.sum_comp (Equiv.addLeft x) (fun y ↦ indicator (c y=c x))
    have point (z : ZMod p) : hit z - indicator (oneModFourWeight z=0) ≤
        oneModFourWeight z * indicator (c x=c (x+1) ∧ c x=c (x+z)) := by
      by_cases a : quadraticChar (ZMod p) z = 1 <;>
        by_cases b : quadraticChar (ZMod p) (z-1) = -1 <;>
        by_cases e : c (x+z)=c x <;> simp_all [hit, oneModFourWeight, indicator] <;> split <;> decide
    have h := sum_le_sum (s:=univ) (fun z _ ↦ point z)
    rw [sum_sub_distrib, mass] at h
    simpa only [indicator, sum_boole, K, cost] using h
  have aggregate : cycleEdges c true*(cycleMass c true-K) +
      cycleEdges c false*(cycleMass c false-K) ≤ ∑ x, cost x := by
    unfold cycleEdges
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases he : c x=c (x+1)
    · have lower := localBound x he
      cases col : c x <;> simp_all
    · cases col : c x <;> cases nextCol : c (x+1) <;> simp_all [cost, indicator]
  have algebra : 4*(cycleEdges c true*(cycleMass c true-K) +
      cycleEdges c false*(cycleMass c false-K)) =
      (cycleEdges c true+cycleEdges c false)*((p:ℤ)-3) +
        2*(cycleMass c true-cycleMass c false)^2 := by
    linear_combination (cycleEdges c true+cycleEdges c false)*(2*cycle_mass_sum c - holes) +
      2*(cycleMass c true-cycleMass c false)*cycle_edge_balance c
  rw [one_mod_four_edge_count p h4, add_sub_cancel_left, ← algebra]
  exact mul_le_mul_of_nonneg_left aggregate (by decide)

#print axioms one_mod_four_edge_mass_bound
#print axioms one_mod_four_edge_count
#print axioms one_mod_four_weight_counts
end PowerPatterns

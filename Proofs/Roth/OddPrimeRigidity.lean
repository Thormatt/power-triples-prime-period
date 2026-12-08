module

public import Proofs.Roth.OddPrimeEdges

/-! A two-colouring of a cycle with a unique monochromatic edge alternates along
the complementary path. Translation and colour exchange preserve its power-triple count. -/

@[expose] public section
namespace PowerPatterns
open Finset

/-- Starting just beyond the only agreeing edge, the colours alternate up to the wrap. -/
theorem unique_edge_alternates {p : ℕ} [NeZero p] (c : ZMod p → Bool) (y : ZMod p)
    (hy : c y = c (y+1)) (hu : ∀ z, c z = c (z+1) → z = y)
    (i : ℕ) (hi : i < p) :
    c (y+1+(i : ZMod p)) = if i%2=0 then c y else !(c y) := by
  induction i with
  | zero => simpa using hy.symm
  | succ i ih =>
    have hne : y+1+(i : ZMod p) ≠ y := by
      intro he
      have hz : ((i+1 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination he
      have hd := (ZMod.natCast_eq_zero_iff (i+1) p).mp hz
      have := Nat.le_of_dvd (by omega : 0 < i+1) hd
      omega
    have cf : c (y+1+(i : ZMod p)) ≠ c ((y+1+(i : ZMod p))+1) :=
      fun h ↦ hne (hu _ h)
    have flip : c ((y+1+(i : ZMod p))+1) = !(c (y+1+(i : ZMod p))) := by
      cases a : c (y+1+(i : ZMod p)) <;> cases b : c ((y+1+(i : ZMod p))+1) <;> simp_all
    rw [Nat.cast_succ, ← add_assoc, flip, ih (by omega)]
    by_cases heven : i%2=0
    · simp [heven, show ¬ (i+1)%2=0 by omega]
    · simp [heven, show (i+1)%2=0 by omega]

/-- The unique agreeing edge of the alternating word runs from the final residue to zero. -/
theorem alternating_unique_edge {p : ℕ} [NeZero p] (h4 : p%4=3) :
    ∃! y : ZMod p, alternatingColour y.val = alternatingColour (y+1).val := by
  have hp : 1 < p := by omega
  let : Fact (1 < p) := ⟨hp⟩
  let y : ZMod p := ((p-1 : ℕ) : ZMod p)
  have hv : y.val = p-1 := ZMod.val_natCast_of_lt (by omega)
  refine ⟨y, ?_, ?_⟩
  · change alternatingColour y.val = alternatingColour (y+1).val
    rw [ZMod.val_add, ZMod.val_one, hv, show p-1+1=p by omega, Nat.mod_self]
    simp [alternatingColour, show (p-1)%2=0 by omega]
  · intro z he
    have hz := z.val_lt
    have hvz : z.val = p-1 := by
      by_contra hn
      rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)] at he
      simp only [alternatingColour, decide_eq_decide] at he
      omega
    exact ZMod.val_injective p (hvz.trans hv.symm)

/-- Casting a natural residue to the canonical alternating word preserves every tile. -/
theorem periodHits_val_alternating {p : ℕ} (k : ℕ) :
    periodHits p (monoCell p k (periodColour p (fun x ↦ alternatingColour x.val))) =
      periodHits p (monoCell p k alternatingColour) := by
  congr 1
  funext d x
  simp only [monoCell, periodColour, ZMod.val_natCast, Nat.mod_mod]

private theorem alternating_shift_of_unique_edge {p : ℕ} [NeZero p] (c : ZMod p → Bool)
    (hu : ∃! y, c y = c (y+1)) :
    ∃ s : ZMod p, ∃ b : Bool, ∀ x : ZMod p, c (s+x) =
      if b then alternatingColour x.val else !(alternatingColour x.val) := by
  obtain ⟨y, hy, hu⟩ := hu
  refine ⟨y+1, c y, fun x ↦ ?_⟩
  have h := unique_edge_alternates c y hy hu x.val x.val_lt
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  cases c y <;> by_cases he : x.val%2=0 <;> simp [alternatingColour, he]

/-- One agreeing edge characterizes the translates and colour exchanges of the
alternating word on a cycle of length three modulo four. -/
theorem unique_edge_iff_alternating_shift {p : ℕ} [NeZero p] (h4 : p%4=3)
    (c : ZMod p → Bool) :
    (∃! y, c y=c (y+1)) ↔ ∃ s : ZMod p, ∃ b : Bool, ∀ x : ZMod p,
      c (s+x) = if b then alternatingColour x.val else !(alternatingColour x.val) := by
  refine ⟨alternating_shift_of_unique_edge c, ?_⟩
  rintro ⟨s, b, hc⟩
  have he (x : ZMod p) : c (s+x) = c (s+x+1) ↔
      alternatingColour x.val = alternatingColour (x+1).val := by
    rw [add_assoc, hc, hc]
    cases b <;> simp
  obtain ⟨y, hy, huy⟩ := alternating_unique_edge h4
  refine ⟨s+y, (he y).2 hy, ?_⟩
  intro z hz
  have hs : s+(z-s)=z := by abel
  have hh := huy (z-s) ((he (z-s)).1 (by simpa only [hs] using hz))
  linear_combination hh

/-- Any colouring with precisely one agreeing edge has the alternating tile count
for every power. This statement does not require primality. -/
theorem unique_edge_periodHits {p : ℕ} [NeZero p] (c : ZMod p → Bool) (k : ℕ)
    (hu : ∃! y, c y = c (y+1)) :
    periodHits p (monoCell p k (periodColour p c)) =
      periodHits p (monoCell p k alternatingColour) := by
  obtain ⟨s, b, hw⟩ := alternating_shift_of_unique_edge c hu
  let canon (x : ZMod p) := alternatingColour x.val
  rw [← periodHits_val_alternating (p:=p) k, prime_period_as_sum, prime_period_as_sum]
  apply sum_congr rfl
  intro d _
  let f (x : ZMod p) : ℤ := if c x = c (x+d) ∧ c x = c (x+d^k) then 1 else 0
  change (∑ x, f x) = _
  rw [← Equiv.sum_comp (Equiv.addLeft s) f]
  apply sum_congr rfl
  intro x _
  change (if c (s+x) = c (s+x+d) ∧ c (s+x) = c (s+x+d^k) then (1:ℤ) else 0) =
    (if canon x = canon (x+d) ∧ canon x = canon (x+d^k) then 1 else 0)
  rw [add_assoc s x d, add_assoc s x (d^k), hw x, hw (x+d), hw (x+d^k)]
  cases b <;> simp [canon]

#print axioms unique_edge_iff_alternating_shift
#print axioms periodHits_val_alternating
#print axioms unique_edge_periodHits
#print axioms unique_edge_alternates
#print axioms alternating_unique_edge
end PowerPatterns

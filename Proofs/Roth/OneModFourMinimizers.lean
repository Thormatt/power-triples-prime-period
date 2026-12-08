module

public import Proofs.Roth.OneModFourCount
public import Proofs.Roth.OddPrimeRigidity

/-! The exact count is least precisely when the prime cycle has one agreeing edge.
That edge determines the shift, and its colour determines the exchange. -/

@[expose] public section
namespace PowerPatterns
open Finset

private theorem one_edge_iff_count_one {p : ℕ} [NeZero p] (c : ZMod p → Bool) :
    (∃! x, c x = c (x+1)) ↔ cycleEdges c true + cycleEdges c false = 1 := by
  rw [cycle_edges_card, Nat.cast_eq_one]
  simpa using (card_eq_one_iff_existsUnique (s := univ.filter (fun x : ZMod p ↦ c x = c (x+1)))).symm

private theorem one_mod_four_minimum_criteria (p : ℕ) [Fact p.Prime] (h4 : p%4=1)
    (c : ZMod p → Bool) :
    (p:ℤ) + (p/2 : ℕ) ≤ periodHits p (monoCell p (p/2) (periodColour p c)) ∧
      (periodHits p (monoCell p (p/2) (periodColour p c)) = (p:ℤ) + (p/2 : ℕ) ↔
        ∃! x, c x = c (x+1)) := by
  have hp := (Fact.out : p.Prime).one_lt
  have count := one_mod_four_count p h4 c
  let m := cycleEdges c true + cycleEdges c false
  let u := cycleMass c true - cycleMass c false
  change 2*(_ - (p:ℤ)) = u^2 + ((p:ℤ)-2)*m at count
  have mass := cycle_mass_sum c
  have balance := cycle_edge_balance c
  have ht := cycle_edges_nonneg c true
  have hf := cycle_edges_nonneg c false
  have hu : u ≠ 0 := by dsimp [u]; omega
  have hs : 0 < u^2 := sq_pos_of_ne_zero hu
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hp' : 0 < (p:ℤ)-2 := by omega
  have bound := mul_le_mul_of_nonneg_left hm hp'.le
  rw [mul_one] at bound
  refine ⟨by omega, ?_⟩
  rw [one_edge_iff_count_one]
  change _ ↔ m = 1
  constructor
  · intro he
    by_contra hn
    have hl := mul_lt_mul_of_pos_left (show 1 < m by omega) hp'
    rw [mul_one] at hl
    omega
  · intro he
    have diff : u = 1 ∨ u = -1 := by dsimp [m] at he; dsimp [u]; omega
    rcases diff with h|h <;> rw [h, he] at count <;> norm_num at count <;> omega

/-- The finite lower bound, written with p + ⌊p/2⌋ = (3p−1)/2. -/
theorem one_mod_four_lower_bound (p : ℕ) [Fact p.Prime] (h4 : p%4=1) (c : ZMod p → Bool) :
    (p:ℤ) + (p/2 : ℕ) ≤ periodHits p (monoCell p (p/2) (periodColour p c)) :=
  (one_mod_four_minimum_criteria p h4 c).1

private theorem alternating_agrees_iff (p : ℕ) [Fact p.Prime] (hodd : p%2=1) (x : ZMod p) :
    alternatingColour x.val = alternatingColour (x+1).val ↔ x+1=0 := by
  let : Fact (1<p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have hx := x.val_lt
  rw [← ZMod.val_eq_zero, ZMod.val_add, ZMod.val_one]
  simp only [alternatingColour, decide_eq_decide]
  by_cases h : x.val+1=p
  · rw [h, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show x.val+1 < p by omega)]
    omega

private def shiftedWord {p : ℕ} (sb : ZMod p × Bool) (x : ZMod p) : Bool :=
  if sb.2 then alternatingColour (x-sb.1).val else !(alternatingColour (x-sb.1).val)

private theorem shifted_agrees_iff (p : ℕ) [Fact p.Prime] (hodd : p%2=1)
    (sb : ZMod p × Bool) (x : ZMod p) :
    shiftedWord sb x = shiftedWord sb (x+1) ↔ x+1=sb.1 := by
  have h := alternating_agrees_iff p hodd (x-sb.1)
  rw [show x-sb.1+1 = x+1-sb.1 by abel, sub_eq_zero] at h
  cases hb : sb.2 <;> simpa [shiftedWord, hb] using h

private theorem unique_iff_word (p : ℕ) [Fact p.Prime] (hodd : p%2=1) (c : ZMod p → Bool) :
    (∃! x, c x = c (x+1)) ↔ ∃ sb, c = shiftedWord sb := by
  constructor
  · rintro ⟨y, hy, hu⟩
    refine ⟨(y+1, c y), funext fun x ↦ ?_⟩
    let z := x-(y+1)
    have h := unique_edge_alternates c y hy hu z.val z.val_lt
    rw [ZMod.natCast_zmod_val, show y+1+z=x by dsimp [z]; abel] at h
    change c x = if c y then alternatingColour z.val else !(alternatingColour z.val)
    rw [h]
    cases c y <;> by_cases hz : z.val%2=0 <;> simp [alternatingColour, hz]
  · rintro ⟨sb, rfl⟩
    simp_rw [shifted_agrees_iff p hodd]
    exact ⟨sb.1-1, by abel, fun x hx ↦ by linear_combination hx⟩

private theorem word_iff_shift {p : ℕ} (c : ZMod p → Bool) :
    (∃ sb, c = shiftedWord sb) ↔ ∃ s : ZMod p, ∃ b : Bool, ∀ x : ZMod p,
      c (s+x) = if b then alternatingColour x.val else !(alternatingColour x.val) := by
  constructor
  · rintro ⟨⟨s,b⟩, rfl⟩
    exact ⟨s, b, fun x ↦ by simp [shiftedWord]⟩
  · rintro ⟨s,b,h⟩
    exact ⟨(s,b), funext fun x ↦ by simpa [shiftedWord] using h (x-s)⟩

/-- The alternating word attains the bound. -/
theorem alternating_one_mod_four (p : ℕ) [Fact p.Prime] (h4 : p%4=1) :
    periodHits p (monoCell p (p/2) alternatingColour) = (p:ℤ) + (p/2 : ℕ) := by
  rw [← periodHits_val_alternating, (one_mod_four_minimum_criteria p h4 _).2,
    unique_iff_word p (by omega), word_iff_shift]
  exact ⟨0, true, by simp⟩

/-- All equality cases for the new congruence class. -/
theorem one_mod_four_minimizers (p : ℕ) [Fact p.Prime] (h4 : p%4=1) (c : ZMod p → Bool) :
    periodHits p (monoCell p (p/2) (periodColour p c)) = (p:ℤ) + (p/2 : ℕ) ↔
      ∃ s : ZMod p, ∃ b : Bool, ∀ x : ZMod p,
        c (s+x) = if b then alternatingColour x.val else !(alternatingColour x.val) :=
  (one_mod_four_minimum_criteria p h4 c).2.trans
    ((unique_iff_word p (by omega) c).trans (word_iff_shift c))

/-- For any odd prime, the shifts and exchanges are 2p distinct labelled words. -/
theorem alternating_orbit_card (p : ℕ) [Fact p.Prime] (hodd : p%2=1) :
    (univ.filter (fun c : ZMod p → Bool ↦ ∃ s : ZMod p, ∃ b : Bool, ∀ x : ZMod p,
      c (s+x) = if b then alternatingColour x.val else !(alternatingColour x.val))).card = 2*p := by
  classical
  have inj : Function.Injective (@shiftedWord p) := by
    intro a b h
    have he := (shifted_agrees_iff p hodd a (a.1-1)).2 (by abel)
    rw [h, shifted_agrees_iff p hodd] at he
    have hs : a.1 = b.1 := by simpa using he
    have col := congrFun h a.1
    simp [shiftedWord, ← hs, alternatingColour] at col
    exact Prod.ext hs col
  have seteq : (univ.filter (fun c : ZMod p → Bool ↦ ∃ s : ZMod p, ∃ b : Bool, ∀ x : ZMod p,
      c (s+x) = if b then alternatingColour x.val else !(alternatingColour x.val))) =
      univ.image (@shiftedWord p) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image]
    rw [← word_iff_shift]
    exact exists_congr fun _ ↦ eq_comm
  rw [seteq, card_image_of_injective _ inj]
  simp [ZMod.card, Nat.mul_comm]

#print axioms alternating_one_mod_four
#print axioms one_mod_four_lower_bound
#print axioms one_mod_four_minimizers
#print axioms alternating_orbit_card
end PowerPatterns

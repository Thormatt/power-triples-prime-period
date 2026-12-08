module

public import Proofs.Roth.OddPrimeEdges
public import Proofs.Roth.OddPrimeWeights

/-! For an even half-prime exponent, pairing opposite steps cancels the Euler sign
in the sum of pair agreements. The tile count depends only on the colour-class
sizes and the number of agreeing edges. -/

@[expose] public section
namespace PowerPatterns
open Finset

variable {p : ℕ} [NeZero p]

private def same (a b : Bool) : ℤ := if a = b then 1 else 0

private def agreements (c : ZMod p → Bool) (t : ZMod p) : ℤ :=
  ∑ x, same (c x) (c (x+t))

private theorem agreements_neg (c : ZMod p → Bool) (t : ZMod p) :
    agreements c (-t) = agreements c t := by
  unfold agreements
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun x ↦ same (c x) (c (x + -t)))]
  simp [same, eq_comm]

private theorem agreements_zero (c : ZMod p → Bool) : agreements c 0 = p := by
  simp [agreements, same, ZMod.card]

private theorem agreements_one (c : ZMod p → Bool) :
    agreements c 1 = cycleEdges c true + cycleEdges c false := by
  unfold agreements cycleEdges
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases c x <;> cases c (x+1) <;> decide

private theorem sum_agreements (c : ZMod p → Bool) :
    ∑ t, agreements c t = (cycleMass c true)^2 + (cycleMass c false)^2 := by
  unfold agreements
  rw [sum_comm]
  have row (x : ZMod p) : (∑ t, same (c x) (c (x+t))) = cycleMass c (c x) := by
    calc
      _ = ∑ y, same (c x) (c y) := Equiv.sum_comp (Equiv.addLeft x) _
      _ = _ := by
        unfold cycleMass
        apply sum_congr rfl
        intro y _
        cases c x <;> cases c y <;> decide
  simp_rw [row]
  simp only [sq, cycleMass, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases h : c x <;> simp

private theorem triple_row (c : ZMod p → Bool) (d s : ZMod p) :
    2 * (∑ x, if c x = c (x+d) ∧ c x = c (x+s) then (1:ℤ) else 0) =
      agreements c d + agreements c s + agreements c (d-s) - p := by
  have point (a b e : Bool) :
      2 * (if a=b ∧ a=e then (1:ℤ) else 0) =
        same a b + same a e + same e b - 1 := by
    cases a <;> cases b <;> cases e <;> decide
  have shift := Equiv.sum_comp (Equiv.addRight s) (fun x ↦ same (c x) (c (x+(d-s))))
  change (∑ x, same (c (x+s)) (c (x+s+(d-s)))) = agreements c (d-s) at shift
  simp only [show ∀ x : ZMod p, x+s+(d-s)=x+d by intro x; abel] at shift
  rw [mul_sum]
  simp_rw [point]
  simp only [sum_sub_distrib, sum_add_distrib, shift, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one]
  rfl

set_option maxHeartbeats 1200000 in
/-- For every nonzero opposite pair the two differences between the last two
vertices have the same combined agreement count as the fixed shift +1. -/
private theorem mixed_agreements (p : ℕ) [Fact p.Prime] (h4 : p%4=1)
    (c : ZMod p → Bool) (sign : ∀ d : ZMod p, d ≠ 0 → d^(p/2)=1 ∨ d^(p/2)= -1) :
    (∑ d : ZMod p, agreements c (d-d^(p/2))) =
      (∑ d, agreements c d) + p - agreements c 1 := by
  have hp := (Fact.out : p.Prime).one_lt
  have evenK : Even (p/2) := ⟨p/4, by omega⟩
  let H (d : ZMod p) := agreements c (d-d^(p/2))
  let J (d : ZMod p) := agreements c (d-1)
  have pair (d : ZMod p) : H d + H (-d) = J d + J (-d) +
      (if d=0 then 2*((p:ℤ) - agreements c 1) else 0) := by
    by_cases hd : d=0
    · subst d
      simp [H, J, zero_pow (show p/2 ≠ 0 by omega), agreements_neg, agreements_zero]
      ring
    simp only [H, J, hd, ite_false, add_zero, evenK.neg_pow]
    rcases sign d hd with h | h
    · rw [h]
    · rw [h, show d - -1 = -(-d-1) by abel, show -d - -1 = -(d-1) by abel,
        agreements_neg, agreements_neg, add_comm]
  have hs := sum_congr (s₁ := univ) rfl (fun d _ ↦ pair d)
  simp only [sum_add_distrib,
    sum_ite_eq', mem_univ, ite_true] at hs
  have hH : (∑ d, H (-d)) = ∑ d, H d := Equiv.sum_comp (Equiv.neg _) H
  have hJ : (∑ d, J (-d)) = ∑ d, J d := Equiv.sum_comp (Equiv.neg _) J
  have hsJ : (∑ d, J d) = ∑ d, agreements c d := by
    simpa only [J, sub_eq_add_neg, Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight (-1 : ZMod p)) (agreements c)
  change (∑ d, H d) = _
  rw [hH, hJ, hsJ] at hs
  omega

/-- Exact count for every colouring, including the entire zero-step row. -/
theorem one_mod_four_count (p : ℕ) [Fact p.Prime] (h4 : p%4=1) (c : ZMod p → Bool) :
    2 * (periodHits p (monoCell p (p/2) (periodColour p c)) - (p:ℤ)) =
      (cycleMass c true - cycleMass c false)^2 +
        ((p:ℤ)-2)*(cycleEdges c true + cycleEdges c false) := by
  have hp := (Fact.out : p.Prime).one_lt
  have sign (d : ZMod p) (hd : d ≠ 0) : d^(p/2)=1 ∨ d^(p/2)= -1 := by
    apply sq_eq_one_iff.mp
    rw [← pow_mul, show p/2*2=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hd
  have euler (d : ZMod p) : agreements c (d^(p/2)) =
      agreements c 1 + (if d=0 then (p:ℤ)-agreements c 1 else 0) := by
    by_cases hd : d=0
    · simp [hd, zero_pow (show p/2≠0 by omega), agreements_zero]
    rcases sign d hd with h | h <;> simp [h, hd, agreements_neg]
  have rows := sum_congr (s₁ := univ) rfl (fun d _ ↦ triple_row c d (d^(p/2)))
  simp_rw [euler] at rows
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul, mixed_agreements p h4 c sign,
    sum_agreements, agreements_one] at rows
  rw [prime_period_as_sum]
  nlinarith only [rows, congrArg (fun x : ℤ ↦ x^2) (cycle_mass_sum c)]

#print axioms one_mod_four_count
end PowerPatterns

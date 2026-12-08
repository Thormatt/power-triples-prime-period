module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.JacobiSum.Basic

/-! # Overlap of the nonzero squares and their reflection around one

Counting the two exceptional points 0 and 1 separately reduces the overlap
to the Jacobi sum of the quadratic character with itself. -/

@[expose] public section

namespace PowerPatterns
open Finset

/-- The nonzero quadratic residues whose complement to one is also a nonzero square. -/
def squareOverlap (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun x ↦ quadraticChar (ZMod p) x = 1 ∧ quadraticChar (ZMod p) (1-x) = 1

theorem odd_square_overlap (p : ℕ) [Fact p.Prime] (h4 : p%4=3) :
    4*(squareOverlap p).card + 3 = p := by
  classical
  let χ := quadraticChar (ZMod p)
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hsum : ∑ x : ZMod p, χ x = 0 := quadraticChar_sum_zero hchar
  have hrefl : ∑ x : ZMod p, χ (1-x) = 0 := by
    simpa only [Equiv.subLeft_apply] using ((Equiv.subLeft (1 : ZMod p)).sum_comp χ).trans hsum
  have hprod : (∑ x : ZMod p, χ x*χ (1-x)) = 1 := by
    have hj := jacobiSum_nontrivial_inv (χ := χ) (quadraticChar_ne_one hchar)
    rw [(quadraticChar_isQuadratic (ZMod p)).inv] at hj
    rw [quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_three_mod_four h4, neg_neg] at hj
    exact hj
  let A := squareOverlap p
  have indicator (x : ZMod p) :
      (1+χ x)*(1+χ (1-x)) =
        (if x ∈ A then (4:ℤ) else 0) + (if x=0 then 2 else 0) + (if x=1 then 2 else 0) := by
    by_cases hz : x=0
    · subst x; simp [A,squareOverlap,χ]
    by_cases ho : x=1
    · subst x; simp [A,squareOverlap,χ]
    have hy : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm ho)
    have h1 := quadraticChar_dichotomy (F:=ZMod p) hz
    have h2 := quadraticChar_dichotomy (F:=ZMod p) hy
    simp only [A,squareOverlap,mem_filter,mem_univ,true_and,χ,hz,ho,ite_false,add_zero]
    rcases h1 with a|a <;> rcases h2 with b|b <;> rw [a,b] <;> decide
  have he := sum_congr (s₁:=univ) rfl (fun x _ ↦ indicator x)
  have scale : (∑ x : ZMod p, if x ∈ A then (4:ℤ) else 0) = 4*(A.card : ℤ) := by
    rw [← sum_filter]
    simp [mul_comm]
  simp only [add_mul, mul_add, mul_one, one_mul, sum_add_distrib, scale, hsum, hrefl, hprod,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true] at he
  change 4*A.card + 3 = p
  omega

theorem odd_square_overlap_card (p : ℕ) [Fact p.Prime] (h4 : p%4=3) :
    (squareOverlap p).card = (p-3)/4 := by have := odd_square_overlap p h4; omega

/-- Half-power characterization of the nonzero quadratic residues. -/
theorem half_power_residue_iff (p : ℕ) [Fact p.Prime] (h4 : p%4=3) (x : ZMod p) :
    x^(p/2) = 1 ↔ quadraticChar (ZMod p) x = 1 := by
  by_cases hx : x = 0
  · subst x
    simp [zero_pow (show p/2≠0 by omega)]
  exact (ZMod.euler_criterion p hx).symm.trans (quadraticChar_one_iff_isSquare hx).symm

theorem half_power_overlap_card (p : ℕ) [Fact p.Prime] (h4 : p%4=3) :
    ((univ.filter (fun x : ZMod p ↦ x^(p/2) = 1)) ∩
      univ.filter (fun x : ZMod p ↦ (1-x)^(p/2) = 1)).card = (p-3)/4 := by
  rw [← odd_square_overlap_card p h4]
  congr 1
  ext x
  simp [squareOverlap, half_power_residue_iff p h4]

#print axioms half_power_overlap_card
#print axioms odd_square_overlap_card
end PowerPatterns

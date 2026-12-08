module

public import Proofs.Roth.OddPrimeOverlap
public import Mathlib.Algebra.BigOperators.Intervals

/-! Negation identifies the two halves of the character sum. The undirected
Paley parameters follow separately from the quadratic Jacobi sum. -/

@[expose] public section
namespace PowerPatterns
open Finset

/-- The quadratic excess vanishes on the first half of the nonzero residues. -/
theorem one_mod_four_half_excess (p : ℕ) [Fact p.Prime] (h4 : p%4=1) :
    (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) = 0 := by
  let f (n : ℕ) := legendreSym p n
  let k := p/2
  have hp : p = (k+k)+1 := by dsimp [k]; omega
  have full : (∑ n ∈ range p, f n) = 0 := by
    have total := quadraticChar_sum_zero (F := ZMod p)
      (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n]; omega)
    rw [← Fin.sum_univ_eq_sum_range f]
    cases p with
    | zero => simp at h4
    | succ q =>
      change (∑ i : Fin (q+1), quadraticChar (ZMod (q+1)) _) = 0
      convert! total using 1
      apply sum_congr rfl
      intro i _
      congr 1
      simp only [Int.cast_natCast]
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have halves := sum_range_succ' f (k+k)
  rw [← hp, full, sum_range_add, show f 0 = 0 by simp [f]] at halves
  have paired (j : ℕ) (hj : j ∈ range k) : f (k+j+1) = f (k-1-j+1) := by
    have hj' := mem_range.mp hj
    have eq : ((k+j+1:ℕ):ℤ) = (p:ℤ) - ((k-1-j+1:ℕ):ℤ) := by omega
    simp only [f, eq]
    have red (a : ℤ) : legendreSym p ((p:ℤ)-a) = legendreSym p (-a) := by
      simp [legendreSym]
    rw [red, legendreSym.at_neg (by omega : p ≠ 2), ZMod.χ₄_nat_one_mod_four h4, one_mul]
  have reflected := sum_congr rfl paired
  rw [sum_range_reflect (fun j ↦ f (j+1))] at reflected
  change (∑ j ∈ range k, f (j+1)) = 0
  omega

/-- Write χ for the quadratic character. Two vertices at nonzero displacement t
in the Paley graph have (p−3−2χ(t))/4 common neighbours. -/
theorem one_mod_four_paley_overlap (p : ℕ) [Fact p.Prime] (h4 : p%4=1)
    (t : ZMod p) (ht : t ≠ 0) :
    4 * (((univ.filter fun z : ZMod p ↦ quadraticChar (ZMod p) z = 1 ∧
      quadraticChar (ZMod p) (z-t) = 1).card) : ℤ) =
        (p:ℤ)-3-2*quadraticChar (ZMod p) t := by
  let χ := quadraticChar (ZMod p)
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have evenχ (x : ZMod p) : χ (-x) = χ x := by
    rw [← neg_one_mul x, map_mul]
    simp [χ, quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_one_mod_four h4]
  have total : ∑ x, χ x = 0 := quadraticChar_sum_zero hchar
  have translated : ∑ x, χ (x-t) = 0 := by
    simpa only [Equiv.coe_addRight, sub_eq_add_neg] using (Equiv.sum_comp (Equiv.addRight (-t)) χ).trans total
  have jac : (∑ x : ZMod p, χ x * χ (1-x)) = -1 := by
    have hj := jacobiSum_nontrivial_inv (χ := χ) (quadraticChar_ne_one hchar)
    rw [(quadraticChar_isQuadratic (ZMod p)).inv] at hj
    rw [quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_one_mod_four h4] at hj
    exact hj
  have product : (∑ z, χ z * χ (z-t)) = -1 := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ t ht) (fun z ↦ χ z * χ (z-t)), ← jac]
    apply sum_congr rfl
    intro u _
    change χ (t*u) * χ (t*u-t) = _
    rw [show t*u-t = t*(-(1-u)) by ring, map_mul, map_mul, evenχ]
    rcases quadraticChar_dichotomy (F:=ZMod p) ht with h|h <;> change χ t = _ at h <;> rw [h] <;> ring
  let S := univ.filter (fun z : ZMod p ↦ χ z=1 ∧ χ (z-t)=1)
  have indicator (z : ZMod p) :
      (1+χ z)*(1+χ (z-t)) = (if z ∈ S then (4:ℤ) else 0) +
        (if z=0 then 1+χ t else 0) + (if z=t then 1+χ t else 0) := by
    by_cases hz : z=0
    · subst z
      simp [S, χ, ht.symm, show quadraticChar (ZMod p) (-t) = χ t from evenχ t]
    by_cases he : z=t
    · subst z; simp [S, χ, hz]
    simp only [S, mem_filter, mem_univ, true_and, hz, he, ite_false, add_zero, χ]
    rcases quadraticChar_dichotomy (F:=ZMod p) hz with a|a <;>
      rcases quadraticChar_dichotomy (F:=ZMod p) (sub_ne_zero.mpr he) with b|b <;>
      rw [a, b] <;> decide
  have h := sum_congr (s₁ := univ) rfl (fun z _ ↦ indicator z)
  have hs : (∑ z : ZMod p, if z ∈ S then (4:ℤ) else 0) = 4*(S.card:ℤ) := by simp [mul_comm]
  simp only [add_mul, mul_add, mul_one, one_mul, sum_add_distrib, total, translated, product,
    hs, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true] at h
  change 4*(S.card:ℤ) = (p:ℤ)-3-2*χ t
  omega

#print axioms one_mod_four_half_excess
#print axioms one_mod_four_paley_overlap
end PowerPatterns

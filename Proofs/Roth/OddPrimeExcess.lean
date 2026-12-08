module

public import Proofs.Roth.OddPrimeTile
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Quadratic excess and the alternating half-prime tile

For p = 3 mod 4, reflection swaps the odd and even nonzero steps and negates
their Legendre symbols. Each even step 2j paired with p−2j contributes
1−χ(2j) starts. -/

@[expose] public section

namespace PowerPatterns
open Finset

private def goodStep (p k d : ℕ) : ℤ :=
  if d ≠ 0 ∧ ((d^k%p=1 ∧ d%2=1) ∨ (d^k%p=p-1 ∧ d%2=0)) then 1 else 0

private theorem euler_plus {p d : ℕ} [Fact p.Prime] (hp : p.Prime)
    (h : legendreSym p d = 1) : d^(p/2)%p = 1 := by
  have hpow := legendreSym.eq_pow p (d : ℤ)
  rw [h] at hpow
  have he : ((d^(p/2) : ℕ) : ZMod p) = 1 := by simpa using hpow.symm
  simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt]
    using congrArg ZMod.val he

private theorem euler_minus {p d : ℕ} [Fact p.Prime] (hp : p.Prime)
    (h : legendreSym p d = -1) : d^(p/2)%p = p-1 := by
  have hpow := legendreSym.eq_pow p (d : ℤ)
  rw [h] at hpow
  have he : ((d^(p/2) : ℕ) : ZMod p) = -1 := by simpa using hpow.symm
  have hv : (-1 : ZMod p).val = p-1 := by
    cases p with
    | zero => exact (Nat.not_prime_zero hp).elim
    | succ r => exact ZMod.val_neg_one r
  simpa only [ZMod.val_natCast, hv] using congrArg ZMod.val he

private theorem reflected_symbol {p a : ℕ} [Fact p.Prime] (h4 : p%4=3) (ha : a ≤ p) :
    legendreSym p (p-a : ℕ) = -legendreSym p a := by
  have he : legendreSym p (p-a : ℕ) = legendreSym p (-(a:ℤ)) := by
    unfold legendreSym
    congr 1
    push_cast [Nat.cast_sub ha]
    simp
  rw [he, legendreSym.at_neg (by omega : p ≠ 2), ZMod.χ₄_nat_three_mod_four h4]
  ring

private theorem even_odd_pair {p j : ℕ} [Fact p.Prime] (hp : p.Prime) (h4 : p%4=3)
    (hj : j < p/2) :
    goodStep p (p/2) (p-2*(j+1)) + goodStep p (p/2) (2*(j+1)) =
      1 - legendreSym p 2 * legendreSym p (j+1 : ℕ) := by
  let a := 2*(j+1)
  have ha : 0 < a ∧ a < p := by dsimp [a]; omega
  have ha0 : ((a:ℤ) : ZMod p) ≠ 0 := by
    have hv : (a:ZMod p).val = a := ZMod.val_natCast_of_lt ha.2
    intro he
    simp only [Int.cast_natCast] at he
    rw [he, ZMod.val_zero] at hv
    omega
  have hr := reflected_symbol h4 ha.2.le
  have par : a%2=0 := by dsimp [a]; omega
  have hneg : (p-a)%2=1 := by omega
  have hmul : legendreSym p a = legendreSym p 2 * legendreSym p (j+1 : ℕ) := by
    dsimp [a]
    exact legendreSym.mul _ _ _
  rw [← hmul]
  change goodStep p (p/2) (p-a) + goodStep p (p/2) a = _
  have hp1 : p-1 ≠ 1 := by omega
  obtain h|h := legendreSym.eq_one_or_neg_one p ha0
  · have hh : legendreSym p (p-a : ℕ) = -1 := by omega
    simp [goodStep, euler_plus hp h, euler_minus hp hh, par, hneg, hp1, Ne.symm hp1, h,
      show a ≠ 0 by omega, show p-a ≠ 0 by omega]
  · have hh : legendreSym p (p-a : ℕ) = 1 := by omega
    simp [goodStep, euler_minus hp h, euler_plus hp hh, par, hneg, hp1, Ne.symm hp1, h,
      show a ≠ 0 by omega, show p-a ≠ 0 by omega]

private theorem split_parity (f : ℕ → ℤ) (m : ℕ) :
    (∑ d ∈ range (2*m+1), f d) = f 0 +
      (∑ j ∈ range m, f (2*j+1)) + ∑ j ∈ range m, f (2*(j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (n:=m), sum_range_succ (n:=m)]
    rw [show 2*m+1+1 = 2*(m+1) by omega]
    ring

private theorem sum_good_steps (p : ℕ) [Fact p.Prime] (h4 : p%4=3) :
    (∑ d ∈ range p, goodStep p (p/2) d) = (p/2 : ℕ)
      - legendreSym p 2 * (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) := by
  let m := p/2
  let f := goodStep p m
  have hp : p = 2*m+1 := by dsimp [m]; omega
  have split' := split_parity f m
  rw [← hp] at split'
  have zero : f 0 = 0 := by simp [f,goodStep]
  have reflected : (∑ j ∈ range m, f (2*j+1)) =
      ∑ j ∈ range m, f (p-2*(j+1)) := by
    rw [← sum_range_reflect (fun j ↦ f (2*j+1)) m]
    exact sum_congr rfl fun j hj ↦ congrArg f (by have := mem_range.mp hj; omega)
  rw [zero, zero_add, reflected, ← sum_add_distrib] at split'
  change (∑ j ∈ range p, f j) = _
  rw [split']
  calc
    _ = ∑ j ∈ range m, (1-legendreSym p 2*legendreSym p (j+1 : ℕ)) :=
      sum_congr rfl fun j hj ↦ even_odd_pair (Fact.out : p.Prime) h4 (mem_range.mp hj)
    _ = _ := by simp [sum_sub_distrib, ← mul_sum, m]

/-- For p ≡ 3 mod 4 the excess of quadratic residues in the first half-period
gives the exact monochromatic count at degree (p−1)/2. Here p+p/2 is (3p−1)/2. -/
theorem alternating_half_prime_excess (p : ℕ) [Fact p.Prime] (h4 : p%4=3) :
    periodHits p (monoCell p (p/2) alternatingColour) =
      (p : ℤ) + (p/2 : ℕ) -
        legendreSym p 2 * (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) := by
  have hodd : Odd p := ⟨p/2, by omega⟩
  rw [half_prime_tile (Fact.out : p.Prime) hodd (by omega : 2*(p/2)=p-1)]
  have hc : ((oddPrimeSteps p (p/2)).card : ℤ) = ∑ d ∈ range p, goodStep p (p/2) d := by
    simp [goodStep, oddPrimeSteps]
  rw [hc, sum_good_steps p h4]
  ring

/-- The corresponding exact limit on integer intervals. -/
theorem alternating_half_prime_density (p : ℕ) [Fact p.Prime] (h4 : p%4=3) :
    Filter.Tendsto
      (fun N ↦ (monoPowerCount p (p/2) N alternatingColour : ℝ) / (powerTotal (p/2) N : ℝ))
      Filter.atTop (nhds ((((p : ℤ)+(p/2 : ℕ) -
        legendreSym p 2 * (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) : ℤ) : ℝ) / (p : ℝ)^2)) := by
  have ht := monochrome_power_density p (p/2) (Fact.out : p.Prime).pos alternatingColour
  rwa [alternating_half_prime_excess p h4] at ht

#print axioms alternating_half_prime_excess
#print axioms alternating_half_prime_density

end PowerPatterns

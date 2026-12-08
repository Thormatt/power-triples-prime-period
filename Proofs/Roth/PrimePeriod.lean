module

public import Proofs.Roth.IntervalTransfer
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Prime.Infinite

/-! An alternating coloring on the residues modulo an odd prime gives an exact
density for every positive exponent divisible by the prime minus one. -/

@[expose] public section

namespace PowerPatterns
open Finset

def alternatingColour (n : ℕ) : Bool := decide (n % 2 = 0)

private theorem nonzero_row {p k y : ℕ} (hp : p.Prime) (hk : p-1 ∣ k)
    (hy : 0 < y) (hyp : y < p) :
    y ^ k ≡ 1 [MOD p] := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_mul]
  simpa using (Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.coprime_of_lt_prime hy.ne' hyp hp).symm).pow m

private theorem nonzero_cell {p k y x : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hk : p-1 ∣ k) (hy : 0 < y) (hyp : y < p) (hx : x < p) :
    monoCell p k alternatingColour y x =
      if x = p-1 ∧ y%2=1 then 1 else 0 := by
  have hs : (x+y^k)%p = (x+1)%p := (nonzero_row hp hk hy hyp).add_left x
  obtain ⟨m, hm⟩ := hodd
  unfold monoCell alternatingColour
  rw [hs, Nat.mod_eq_of_lt hx]
  by_cases he : x=p-1
  · have h1 : (x+1)%p=0 := by rw [show x+1=p by omega, Nat.mod_self]
    have h2 : (x+y)%p=y-1 := by
      rw [show x+y=p+(y-1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    simp [he, show (p-1)%2=0 by omega]
    omega
  · have h1 : (x+1)%p=x+1 := Nat.mod_eq_of_lt (by omega)
    simp [he, h1]
    omega

private theorem odd_rows (m : ℕ) :
    (∑ y ∈ range (2*m+1), (if y%2=1 then (1:ℤ) else 0)) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih]
    simp

theorem prime_period_tile {p k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hk : p-1 ∣ k) (hkpos : 0 < k) :
    periodHits p (monoCell p k alternatingColour) = (p:ℤ) + (p/2 : ℕ) := by
  unfold periodHits prefixSum
  have row (y : ℕ) (hy : y ∈ range p) :
      (∑ x ∈ range p, monoCell p k alternatingColour y x) =
        (if y=0 then (p:ℤ) else 0) + (if y%2=1 then 1 else 0) := by
    by_cases hy0 : y=0
    · subst y; simp [monoCell, zero_pow hkpos.ne']
    · simp only [hy0, ↓reduceIte, zero_add]
      have h := sum_congr rfl (fun x (hx : x ∈ range p) =>
        nonzero_cell hp hodd hk (Nat.pos_of_ne_zero hy0) (mem_range.mp hy) (mem_range.mp hx))
      rw [h]
      by_cases hpar : y%2=1 <;> simp [hpar, show p-1<p by have := hp.pos; omega]
  rw [sum_congr rfl row, sum_add_distrib]
  have hodd' := hodd
  obtain ⟨m, hm⟩ := hodd'
  rw [show p = 2*m+1 by omega, odd_rows]
  simp
  omega

/-- Exact limiting monochromatic proportion of the p-periodic alternating
two-coloring. Here p is any odd prime and p−1 divides the positive degree k. -/
theorem alternating_prime_density {p k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hk : p-1 ∣ k) (hkpos : 0 < k) :
    Filter.Tendsto (fun N ↦ (monoPowerCount p k N alternatingColour : ℝ) / (powerTotal k N : ℝ))
      Filter.atTop (nhds ((3*(p:ℝ)-1)/(2*(p:ℝ)^2))) := by
  have h := monochrome_power_density p k hp.pos alternatingColour
  rw [prime_period_tile hp hodd hk hkpos] at h
  convert h using 2
  obtain ⟨m, hm⟩ := hodd
  have hdiv : p/2 = m := by omega
  rw [hdiv]
  push_cast
  have hre : (p:ℝ) = 2*(m:ℝ)+1 := by exact_mod_cast (show p=2*m+1 by omega)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  field_simp
  rw [hre]
  ring

/-- No positive lower bound on the fraction of monochromatic triples can hold
uniformly in the degree, even when only even degrees at least two are considered. -/
theorem arbitrarily_sparse_even_powers (ε : ℝ) (hε : 0 < ε) :
    ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ Even k ∧ ∃ δ : ℝ, δ < ε ∧
      Filter.Tendsto (fun N ↦ (monoPowerCount p k N alternatingColour : ℝ) / (powerTotal k N : ℝ))
        Filter.atTop (nhds δ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2/ε)
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (m+3)
  have hpodd := hp.odd_of_ne_two (by omega)
  have hev : Even (p-1) := by
    obtain ⟨n, hn⟩ := hpodd
    exact ⟨n, by omega⟩
  refine ⟨p, p-1, hp, by omega, hev, _, ?_, alternating_prime_density hp hpodd (dvd_refl _) (by omega)⟩
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hm' : (m:ℝ) ≤ p := by exact_mod_cast (show m ≤ p by omega)
  have hbig := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hm hm')
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [mul_lt_mul_of_pos_right hbig hpR]

#print axioms arbitrarily_sparse_even_powers
#print axioms alternating_prime_density
end PowerPatterns

module

public import Proofs.Roth.OddPrimeTile
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Factorial.Basic

/-! Arbitrarily large odd exponents admit arbitrarily sparse monochromatic power triples. -/

@[expose] public section
namespace PowerPatterns

private theorem prime_three_factor (n : ℕ) :
    n % 4 = 3 → ∃ p, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p a hp ih =>
    intro h
    by_cases h3 : p % 4 = 3
    · exact ⟨p, hp, h3, dvd_mul_right p a⟩
    rw [Nat.mul_mod] at h
    have ha : a % 4 = 3 := by
      have hp4 := Nat.mod_lt p (by decide : 0 < 4)
      have ha4 := Nat.mod_lt a (by decide : 0 < 4)
      interval_cases u : p % 4 <;> simp_all
      omega
    obtain ⟨q, hq, hq4, hd⟩ := ih ha
    exact ⟨q, hq, hq4, dvd_mul_of_dvd_right hd _⟩

private theorem large_prime_three (n : ℕ) : ∃ p > n, p.Prime ∧ p % 4 = 3 := by
  have hf := Nat.factorial_pos n
  obtain ⟨p, hp, hp4, hd⟩ := prime_three_factor (4 * n.factorial - 1) (by omega)
  refine ⟨p, ?_, hp, hp4⟩
  by_contra! h
  have hd' : p ∣ 4 * n.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) _
  have he : 4 * n.factorial - (4 * n.factorial - 1) = 1 := by omega
  exact hp.not_dvd_one (he ▸ Nat.dvd_sub hd' hd)

/-- For any tolerance and any lower bound on the degree, one fixed periodic coloring
has limiting monochromatic fraction below the tolerance for an odd degree above the bound. -/
theorem arbitrarily_sparse_odd_powers (ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ k = p/2 ∧ K < k ∧ 2 ≤ k ∧ Odd k ∧
      ∃ δ : ℝ, δ < ε ∧
        Filter.Tendsto (fun N ↦ (monoPowerCount p k N alternatingColour : ℝ) / (powerTotal k N : ℝ))
          Filter.atTop (nhds δ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2/ε)
  obtain ⟨p, hlarge, hp, hp4⟩ := large_prime_three (m + 2*K + 5)
  have hpOdd : Odd p := ⟨p/2, by omega⟩
  have hkOdd : Odd (p/2) := ⟨p/4, by omega⟩
  refine ⟨p, p/2, hp, hp4, rfl, by omega, by omega, hkOdd, _, ?_,
    monochrome_power_density p (p/2) hp.pos alternatingColour⟩
  have hb := half_prime_tile_le hp hpOdd (k := p/2) (by omega)
  have hbR : (periodHits p (monoCell p (p/2) alternatingColour) : ℝ) ≤ 2*(p:ℝ)-1 := by
    exact_mod_cast hb
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hm' : (m:ℝ) ≤ p := by exact_mod_cast (show m ≤ p by omega)
  have hbig := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hm hm')
  apply (div_lt_iff₀ (by positivity)).mpr
  nlinarith [mul_lt_mul_of_pos_right hbig hpR]

#print axioms arbitrarily_sparse_odd_powers
end PowerPatterns

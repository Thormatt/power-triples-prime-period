module

public import Proofs.Roth.OddPrimeDensity
public import Proofs.Roth.OddPrimeMinimizers
public import Proofs.Roth.OddPrimeOptimal

/-!
# Proved solution

Each statement of `Challenge.lean` is proved from the development under `Proofs/Roth`, which
declares the same definitions (`PowerPatterns.prefixSum`, …) with the same bodies.
-/

public section

namespace PowerTriples

open PowerPatterns Finset

theorem density_lower_bound (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3)
    (c : ZMod p → Bool) :
    ∃ δ : ℝ,
      Filter.Tendsto (fun N ↦ (monoPowerCount p (p/2) N (periodColour p c) : ℝ) /
        (powerTotal (p/2) N : ℝ)) Filter.atTop (nhds δ) ∧
      ((((p : ℤ) + (p/2 : ℕ) - legendreSym p 2 *
        (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) : ℤ) : ℝ) / (p : ℝ)^2) ≤ δ :=
  optimal_half_prime_density p h4 c

theorem alternating_attains (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) :
    Filter.Tendsto
      (fun N ↦ (monoPowerCount p (p/2) N alternatingColour : ℝ) / (powerTotal (p/2) N : ℝ))
      Filter.atTop (nhds ((((p : ℤ) + (p/2 : ℕ) -
        legendreSym p 2 * (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) : ℤ) : ℝ) / (p : ℝ)^2)) :=
  alternating_half_prime_density p h4

theorem minimizers_density (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3)
    (c : ZMod p → Bool) (δ : ℝ)
    (hδ : Filter.Tendsto (fun N ↦ (monoPowerCount p (p/2) N (periodColour p c) : ℝ) /
      (powerTotal (p/2) N : ℝ)) Filter.atTop (nhds δ)) :
    δ = (((p : ℤ) + (p/2 : ℕ) - legendreSym p 2 *
        (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) : ℤ) : ℝ) / (p : ℝ)^2 ↔
      ∃ s : ZMod p, ∃ b : Bool, ∀ x : ZMod p,
        c (s + x) = if b then alternatingColour x.val else !(alternatingColour x.val) := by
  have hq : (0 : ℝ) < (p : ℝ)^2 := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hlim := monochrome_power_density p (p/2) (Fact.out : p.Prime).pos (periodColour p c)
  rw [tendsto_nhds_unique hδ hlim, ← alternating_half_prime_excess p h4,
    div_left_inj₀ hq.ne', Int.cast_inj]
  exact half_prime_minimizers p h4 c

theorem sparse_odd_powers (ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ k = p/2 ∧ K < k ∧ 2 ≤ k ∧ Odd k ∧
      ∃ δ : ℝ, δ < ε ∧
        Filter.Tendsto (fun N ↦ (monoPowerCount p k N alternatingColour : ℝ) / (powerTotal k N : ℝ))
          Filter.atTop (nhds δ) :=
  arbitrarily_sparse_odd_powers ε hε K

end PowerTriples

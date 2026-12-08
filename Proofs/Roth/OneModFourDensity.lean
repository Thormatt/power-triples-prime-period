module

public import Proofs.Roth.OneModFourMinimizers
public import Proofs.Roth.OneModFourCharacter
public import Proofs.Roth.OddPrimeMinimizers

/-! A common interval minimum and equality criterion for every prime p ≥ 5. -/

@[expose] public section
namespace PowerPatterns
open Finset

private theorem prime_mod_four_cases (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    p%4=1 ∨ p%4=3 := by
  have h := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨n,hn⟩ := h
  omega

/-- The Legendre-symbol expression for the alternating count works in both classes. -/
theorem odd_prime_alternating_count (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    periodHits p (monoCell p (p/2) alternatingColour) =
      (p:ℤ) + (p/2 : ℕ) - legendreSym p 2 * ∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ) := by
  rcases prime_mod_four_cases p hp with h|h
  · rw [one_mod_four_half_excess p h, mul_zero, sub_zero, alternating_one_mod_four p h]
  · exact alternating_half_prime_excess p h

private theorem odd_prime_tile_minimizers (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (c : ZMod p → Bool) :
    periodHits p (monoCell p (p/2) (periodColour p c)) =
      periodHits p (monoCell p (p/2) alternatingColour) ↔
      ∃ s : ZMod p, ∃ b : Bool, ∀ x : ZMod p,
        c (s+x) = if b then alternatingColour x.val else !(alternatingColour x.val) := by
  rcases prime_mod_four_cases p hp with h|h
  · rw [alternating_one_mod_four p h]
    exact one_mod_four_minimizers p h c
  · exact half_prime_minimizers p h c

/-- The limiting monochromatic fraction exists for each colouring of period p,
and its sharp lower bound is given by the same character sum for every prime p ≥ 5. -/
theorem odd_prime_density_lower_bound (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (c : ZMod p → Bool) :
    ∃ δ : ℝ,
      Filter.Tendsto (fun N ↦ (monoPowerCount p (p/2) N (periodColour p c) : ℝ) /
        (powerTotal (p/2) N : ℝ)) Filter.atTop (nhds δ) ∧
      ((((p : ℤ) + (p/2 : ℕ) - legendreSym p 2 *
        (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) : ℤ) : ℝ) / (p : ℝ)^2) ≤ δ := by
  rcases prime_mod_four_cases p hp with h|h
  · refine ⟨_, monochrome_power_density p _ (by omega) _, ?_⟩
    rw [one_mod_four_half_excess p h, mul_zero, sub_zero]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast one_mod_four_lower_bound p h c
  · exact optimal_half_prime_density p h c

/-- The alternating colouring attains the common interval lower bound. -/
theorem odd_prime_alternating_density (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    Filter.Tendsto
      (fun N ↦ (monoPowerCount p (p/2) N alternatingColour : ℝ) / (powerTotal (p/2) N : ℝ))
      Filter.atTop (nhds ((((p : ℤ) + (p/2 : ℕ) - legendreSym p 2 *
        (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) : ℤ) : ℝ) / (p : ℝ)^2)) := by
  rw [← odd_prime_alternating_count p hp]
  exact monochrome_power_density p _ (by omega) _

/-- The limit-form equality statement with the quantifiers of the published Challenge. -/
theorem odd_prime_minimizers_density (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (c : ZMod p → Bool) (δ : ℝ)
    (hδ : Filter.Tendsto (fun N ↦ (monoPowerCount p (p/2) N (periodColour p c) : ℝ) /
      (powerTotal (p/2) N : ℝ)) Filter.atTop (nhds δ)) :
    δ = (((p : ℤ) + (p/2 : ℕ) - legendreSym p 2 *
        (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) : ℤ) : ℝ) / (p : ℝ)^2 ↔
      ∃ s : ZMod p, ∃ b : Bool, ∀ x : ZMod p,
        c (s + x) = if b then alternatingColour x.val else !(alternatingColour x.val) := by
  have hlim := monochrome_power_density p (p/2) (by omega) (periodColour p c)
  have hq : (0 : ℝ) < (p : ℝ)^2 := by positivity
  rw [tendsto_nhds_unique hδ hlim, ← odd_prime_alternating_count p hp,
    div_left_inj₀ hq.ne', Int.cast_inj]
  exact odd_prime_tile_minimizers p hp c

/-- Number of labelled colourings attaining the alternating count. -/
theorem odd_prime_minimizer_card (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (univ.filter (fun c : ZMod p → Bool ↦ periodHits p (monoCell p (p/2) (periodColour p c)) =
      periodHits p (monoCell p (p/2) alternatingColour))).card = 2*p := by
  simp_rw [odd_prime_tile_minimizers p hp]
  exact alternating_orbit_card p (by rcases prime_mod_four_cases p hp with h|h <;> omega)

#print axioms odd_prime_alternating_count
#print axioms odd_prime_density_lower_bound
#print axioms odd_prime_alternating_density
#print axioms odd_prime_minimizers_density
#print axioms odd_prime_minimizer_card
end PowerPatterns

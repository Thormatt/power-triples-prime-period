module

public import Proofs.Roth.OddPrimeEdges
public import Proofs.Roth.OddPrimeExcess
public import Proofs.Roth.OddPrimeOverlap
public import Proofs.Roth.OddPrimeRigidity
public import Proofs.Roth.OddPrimeThreshold

/-! The alternating word minimizes the power-triple count among all two-colorings
of the prime cycle at degree (p−1)/2. -/

@[expose] public section
namespace PowerPatterns
open Finset

theorem half_prime_cycle_parameters (p : ℕ) [Fact p.Prime] (h4 : p%4=3) :
    2*(positiveSteps p (p/2)).card+1=p ∧
    4*(reflectedOverlap (positiveSteps p (p/2))).card+3=p := by
  constructor
  · exact positiveSteps_half_card Fact.out ⟨p/2, by omega⟩ (by omega) ⟨p/4, by omega⟩
  · have eq : reflectedOverlap (positiveSteps p (p/2)) =
        (univ.filter (fun x : ZMod p ↦ x^(p/2) = 1)) ∩
        univ.filter (fun x : ZMod p ↦ (1-x)^(p/2) = 1) := by
      ext x
      simp [reflectedOverlap, positiveSteps]
    rw [eq, half_power_overlap_card p h4]
    omega

theorem half_prime_weighted_count (p : ℕ) [Fact p.Prime] (h4 : p%4=3) (c : ZMod p → Bool) :
    periodHits p (monoCell p (p/2) (periodColour p c)) =
      (p:ℤ) + cycleWeightedSum (positiveSteps p (p/2)) c :=
  prime_edge_count Fact.out ⟨p/2, by omega⟩ (by omega) ⟨p/4, by omega⟩ c

theorem alternating_prime_threshold (p : ℕ) [Fact p.Prime] (h4 : p%4=3) :
    4*(periodHits p (monoCell p (p/2) alternatingColour) - (p:ℤ)) ≤ 3*(p:ℤ)-1 := by
  obtain ⟨hs,ho⟩ := half_prime_cycle_parameters p h4
  rw [← periodHits_val_alternating, half_prime_weighted_count p h4, add_sub_cancel_left]
  exact unique_cycle_edge_upper _ _ hs ho (alternating_unique_edge h4)

theorem many_prime_threshold (p : ℕ) [Fact p.Prime] (h4 : p%4=3) (c : ZMod p → Bool)
    (hm : 3 ≤ cycleEdges c true + cycleEdges c false) :
    3*(p:ℤ)-1 ≤ 4*(periodHits p (monoCell p (p/2) (periodColour p c)) - (p:ℤ)) := by
  obtain ⟨hs,ho⟩ := half_prime_cycle_parameters p h4
  rw [half_prime_weighted_count p h4, add_sub_cancel_left]
  exact many_cycle_edges_lower _ _ hs ho hm

/-- The exact finite minimum is attained by alternating the colors around the prime cycle. -/
theorem alternating_half_prime_minimizes (p : ℕ) [Fact p.Prime] (h4 : p%4=3) (c : ZMod p → Bool) :
    periodHits p (monoCell p (p/2) alternatingColour) ≤
      periodHits p (monoCell p (p/2) (periodColour p c)) := by
  rcases cycle_edge_cases c h4 with hu | hm
  · exact (unique_edge_periodHits c _ hu).ge
  · linarith [many_prime_threshold p h4 c hm, alternating_prime_threshold p h4]

/-- Every coloring of period p has interval limit at least the explicit quadratic-excess
value, which is itself the interval limit of the alternating coloring. -/
theorem optimal_half_prime_density (p : ℕ) [Fact p.Prime] (h4 : p%4=3) (c : ZMod p → Bool) :
    ∃ δ : ℝ,
      Filter.Tendsto (fun N ↦ (monoPowerCount p (p/2) N (periodColour p c) : ℝ) /
        (powerTotal (p/2) N : ℝ)) Filter.atTop (nhds δ) ∧
      ((((p : ℤ) + (p/2 : ℕ) - legendreSym p 2 *
        (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) : ℤ) : ℝ) / (p : ℝ)^2) ≤ δ := by
  refine ⟨_, monochrome_power_density p _ (Fact.out : p.Prime).pos _, ?_⟩
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h := alternating_half_prime_minimizes p h4 c
  rw [alternating_half_prime_excess p h4] at h
  exact_mod_cast h

#print axioms alternating_half_prime_minimizes
#print axioms optimal_half_prime_density
end PowerPatterns

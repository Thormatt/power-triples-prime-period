module

public import Proofs.Roth.OddPrimeDensity
public import Proofs.Roth.OddPrimeOptimal
public import Proofs.Roth.OddPrimeParity
public import Proofs.Roth.OddPrimeStrictWeights

/-! Equality in the prime-period minimum forces the location and color of the sole agreeing edge. -/

@[expose] public section
namespace PowerPatterns

theorem half_prime_minimizer_iff_one_edge (p : ℕ) [Fact p.Prime] (h4 : p%4=3)
    (c : ZMod p → Bool) :
    periodHits p (monoCell p (p/2) (periodColour p c)) =
      periodHits p (monoCell p (p/2) alternatingColour) ↔
    ∃! x, c x = c (x+1) := by
  refine ⟨fun heq ↦ ?_, unique_edge_periodHits c _⟩
  rcases cycle_edge_cases c h4 with hu | hm
  · exact hu
  · have halt := alternating_prime_threshold p h4
    by_cases h3 : p % 8 = 3
    · have strict := many_cycle_edges_strict_three_mod_eight p h3 c hm
      rw [half_prime_weighted_count p h4] at heq
      omega
    · have strict := alternating_half_prime_strict_of_seven p (by omega) halt
      have lower := many_prime_threshold p h4 c hm
      omega

/-- The only minimizing p-periodic two-colorings are the translates of the alternating
word and its color exchange. Every choice of the shift and first color attains the minimum. -/
theorem half_prime_minimizers (p : ℕ) [Fact p.Prime] (h4 : p%4=3) (c : ZMod p → Bool) :
    periodHits p (monoCell p (p/2) (periodColour p c)) =
      periodHits p (monoCell p (p/2) alternatingColour) ↔
    ∃ s : ZMod p, ∃ b : Bool, ∀ x : ZMod p,
      c (s+x) = if b then alternatingColour x.val else !(alternatingColour x.val) :=
  (half_prime_minimizer_iff_one_edge p h4 c).trans (unique_edge_iff_alternating_shift h4 c)

#print axioms half_prime_minimizer_iff_one_edge
#print axioms half_prime_minimizers
end PowerPatterns

module

public import Proofs.Roth.OddPrimeWeights

/-! # Threshold for the contribution of monochromatic cycle edges

For two colors the difference of edge counts equals the difference of vertex
counts. Summing the individual edge lower bounds therefore produces the
square of that imbalance, which is at least one on an odd cycle. -/

@[expose] public section

namespace PowerPatterns
open Finset

variable {p : ℕ} [NeZero p]

def cycleWeightedSum (S : Finset (ZMod p)) (c : ZMod p → Bool) : ℤ :=
  ∑ x, if c x = c (x+1) then cycleWeight S c x else 0

private theorem aggregated_lower (S : Finset (ZMod p)) (c : ZMod p → Bool) :
    cycleEdges c true * (cycleMass c true + 2*(S.card:ℤ) - p - (reflectedOverlap S).card) +
    cycleEdges c false * (cycleMass c false + 2*(S.card:ℤ) - p - (reflectedOverlap S).card)
      ≤ cycleWeightedSum S c := by
  unfold cycleEdges cycleWeightedSum
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h := (cycle_weight_bounds S c x).1
  cases ha : c x <;> cases hb : c (x+1) <;> simp [ha] at h ⊢ <;> exact h

/-- Before individual edge gains, the total mass lower bound already reaches the threshold. -/
theorem many_edge_mass_lower (S : Finset (ZMod p)) (c : ZMod p → Bool)
    (hS : 2*S.card+1=p) (hO : 4*(reflectedOverlap S).card+3=p)
    (h : 3 ≤ cycleEdges c true + cycleEdges c false) :
    3*(p:ℤ)-1 ≤ 4*(cycleEdges c true * (cycleMass c true + 2*(S.card:ℤ) - p - (reflectedOverlap S).card) +
      cycleEdges c false * (cycleMass c false + 2*(S.card:ℤ) - p - (reflectedOverlap S).card)) := by
  have hsum := cycle_mass_sum c
  have hbal := cycle_edge_balance c
  let t := cycleEdges c true
  let f := cycleEdges c false
  let a : ℤ := (reflectedOverlap S).card
  let u := cycleMass c true + 2*(S.card:ℤ) - p - a
  let v := cycleMass c false + 2*(S.card:ℤ) - p - a
  have es : 2*(S.card:ℤ)+1=p := by exact_mod_cast hS
  have eo : 4*a+3=p := by dsimp [a]; exact_mod_cast hO
  change t-f = _ at hbal
  change 3 ≤ t+f at h
  have hu : 2*u = 2*a+1+(t-f) := by dsimp [u]; omega
  have hv : 2*v = 2*a+1-(t-f) := by dsimp [v]; omega
  have e : 2*(t*u+f*v) = (t+f)*(2*a+1)+(t-f)^2 := by
    nlinarith only [congrArg (fun x : ℤ ↦ t*x) hu, congrArg (fun x : ℤ ↦ f*x) hv]
  have hn : t-f ≠ 0 := by omega
  have hsq : 0 < (t-f)^2 := sq_pos_of_ne_zero hn
  have ha : 0 ≤ 2*a+1 := by dsimp [a]; positivity
  have hm := mul_le_mul_of_nonneg_right h ha
  change 3*(p:ℤ)-1 ≤ 4*(t*u+f*v)
  linarith

/-- At least three monochromatic edges force weighted cost at least (3p−1)/4. -/
theorem many_cycle_edges_lower (S : Finset (ZMod p)) (c : ZMod p → Bool)
    (hS : 2*S.card+1=p) (hO : 4*(reflectedOverlap S).card+3=p)
    (h : 3 ≤ cycleEdges c true + cycleEdges c false) :
    3*(p:ℤ)-1 ≤ 4*cycleWeightedSum S c := by
  exact (many_edge_mass_lower S c hS hO h).trans
    (mul_le_mul_of_nonneg_left (aggregated_lower S c) (by decide))

/-- A strict gain over the summed mass bounds strictly exceeds the threshold. -/
theorem many_cycle_edges_strict_of_strict_aggregate (S : Finset (ZMod p)) (c : ZMod p → Bool)
    (hS : 2*S.card+1=p) (hO : 4*(reflectedOverlap S).card+3=p)
    (h : 3 ≤ cycleEdges c true + cycleEdges c false)
    (gain : cycleEdges c true * (cycleMass c true + 2*(S.card:ℤ) - p - (reflectedOverlap S).card) +
      cycleEdges c false * (cycleMass c false + 2*(S.card:ℤ) - p - (reflectedOverlap S).card) < cycleWeightedSum S c) :
    3*(p:ℤ)-1 < 4*cycleWeightedSum S c := by
  exact (many_edge_mass_lower S c hS hO h).trans_lt
    (mul_lt_mul_of_pos_left gain (by decide))

/-- One monochromatic edge costs at most (3p−1)/4. -/
theorem unique_cycle_edge_upper (S : Finset (ZMod p)) (c : ZMod p → Bool)
    (_hS : 2*S.card+1=p) (hO : 4*(reflectedOverlap S).card+3=p)
    (h : ∃! x, c x = c (x+1)) :
    4*cycleWeightedSum S c ≤ 3*(p:ℤ)-1 := by
  have hc : (univ.filter fun x : ZMod p ↦ c x = c (x+1)).card = 1 := by
    apply card_eq_one_iff_existsUnique.mpr
    simpa using h
  obtain ⟨x,hx,hu⟩ := h
  have only : cycleWeightedSum S c = cycleWeight S c x := by
    unfold cycleWeightedSum
    rw [sum_eq_single x]
    · simp [hx]
    · intro y _ hy; simp [show c y ≠ c (y+1) from fun he ↦ hy (hu y he)]
    · simp
  have edges := cycle_edges_card c
  rw [hc] at edges
  have hub := (cycle_weight_bounds S c x).2
  have esum := cycle_mass_sum c
  have ebal := cycle_edge_balance c
  have ht := cycle_edges_nonneg c true
  have hf := cycle_edges_nonneg c false
  have eo : 4*((reflectedOverlap S).card:ℤ)+3=p := by exact_mod_cast hO
  rw [only]
  cases hcx : c x <;> rw [hcx] at hub <;> omega

#print axioms many_cycle_edges_lower
#print axioms unique_cycle_edge_upper
end PowerPatterns

module

public import Proofs.Roth.OddPrimeThreshold
public import Proofs.Roth.OddPrimeEdges
public import Proofs.Roth.OddPrimeOverlap
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! A gap at the first position after a monochromatic run gives a strict edge
weight bound when both corresponding displacements are nonsquares. -/
@[expose] public section
namespace PowerPatterns
open Finset

variable {p : ℕ} [NeZero p]

private theorem edge_weight_strict (S : Finset (ZMod p)) (c : ZMod p → Bool) (x : ZMod p)
    (h2 : (2:ZMod p) ∉ S) (hn : (-1:ZMod p) ∉ S) (hm : c (x+2) ≠ c x) :
    cycleMass c (c x) + 2*(S.card:ℤ) - p - (reflectedOverlap S).card < cycleWeight S c x := by
  classical
  let c' := Function.update c (x+2) (c x)
  have hx : x≠x+2 := fun e => hm (congrArg c e.symm)
  have hh : c' x=c x := Function.update_of_ne hx _ _
  have hmass : cycleMass c' (c x) = cycleMass c (c x) + 1 := by
    unfold cycleMass
    have eq (v : ZMod p) : (if c' v = c x then (1:ℤ) else 0) =
        (if c v = c x then 1 else 0) + (if v=x+2 then 1 else 0) := by
      by_cases h : v=x+2
      · subst v; simp [c',hm]
      · simp [c',h]
    simp_rw [eq]
    simp [sum_add_distrib]
  have hweight : cycleWeight S c' x = cycleWeight S c x := by
    unfold cycleWeight
    apply sum_congr rfl
    intro r hr
    have ha : x+r ≠ x+2 := by
      intro he
      exact h2 ((add_left_cancel he) ▸ hr)
    have hb : x+1-r ≠ x+2 := by
      intro he
      have hn' : r= -1 := by linear_combination -he
      exact hn (hn' ▸ hr)
    simp [c',ha,hb,hx]
  have lo := (cycle_weight_bounds S c' x).1
  rw [hh,hmass,hweight] at lo
  omega

/-- Starting from an agreeing edge, propagation to its successor would force
the whole cyclic coloring to be constant. -/
private theorem strict_point_of_nonconstant (c : ZMod p → Bool) (a : ZMod p)
    (ha : c a = c (a+1)) (hconst : ¬∀ z, c z = c a) :
    ∃ x, c x=c (x+1) ∧ c (x+2) ≠ c x := by
  by_contra! hh
  have step (n : ℕ) : c (a+n)=c a ∧ c (a+n+1)=c a := by
    induction n with
    | zero => simpa using ha.symm
    | succ n ih =>
      have h := hh (a+n) (ih.1.trans ih.2.symm)
      rw [Nat.cast_succ]
      constructor
      · simpa [add_assoc] using ih.2
      · convert h.trans ih.1 using 2; ring
  apply hconst
  intro z
  simpa using (step (z-a).val).1

private theorem missing_two {p : ℕ} [Fact p.Prime] (h8 : p%8=3) :
    (2:ZMod p) ∉ positiveSteps p (p/2) ∧ (-1:ZMod p) ∉ positiveSteps p (p/2) := by
  have h4 : p%4=3 := by omega
  have h2 := ZMod.exists_sq_eq_two_iff (p:=p) (by omega : p≠2)
  have hn := ZMod.exists_sq_eq_neg_one_iff (p:=p)
  have h1 : ¬IsSquare (2:ZMod p) := by rw [h2]; omega
  have hN : ¬IsSquare (-1:ZMod p) := by rw [hn]; omega
  have h1' := (quadraticChar_neg_one_iff_not_isSquare (F:=ZMod p)).mpr h1
  have hN' := (quadraticChar_neg_one_iff_not_isSquare (F:=ZMod p)).mpr hN
  simp only [positiveSteps, mem_filter, mem_univ, true_and, half_power_residue_iff p h4, h1',hN']
  decide


theorem many_cycle_edges_strict_three_mod_eight (p : ℕ) [Fact p.Prime] (h8 : p%8=3)
    (c : ZMod p → Bool) (hm : 3 ≤ cycleEdges c true + cycleEdges c false) :
    3*(p:ℤ)-1 < 4*cycleWeightedSum (positiveSteps p (p/2)) c := by
  let S := positiveSteps p (p/2)
  have h4 : p%4=3 := by omega
  have hS : 2*S.card+1=p := positiveSteps_half_card (Fact.out : p.Prime)
    (show Odd p from ⟨p/2, by omega⟩) (by omega) (show Odd (p/2) from ⟨p/4, by omega⟩)
  have hcard : (reflectedOverlap S).card = (p-3)/4 := by
    rw [← half_power_overlap_card p h4]
    congr 1
    ext x
    simp [reflectedOverlap,S,positiveSteps]
  have hO : 4*(reflectedOverlap S).card+3=p := by omega
  have hedge := cycle_edges_card c
  have hex : 0 < (univ.filter (fun x : ZMod p => c x=c (x+1))).card := by omega
  obtain ⟨a,ha'⟩ := card_pos.mp hex
  have ha := (mem_filter.mp ha').2
  by_cases hc : ∀ z, c z=c a
  · have cc : c = fun _ => c a := funext hc
    have he : cycleWeightedSum S c = (p:ℤ)*(2*(S.card:ℤ)) := by
      conv_lhs => rw [cc]
      simp [cycleWeightedSum,cycleWeight,ZMod.card,mul_comm]
    change _ < 4*cycleWeightedSum S c
    rw [he]
    have hp3 : (3:ℤ) ≤ p := by exact_mod_cast (show 3≤p by omega)
    have hSC : 2*(S.card:ℤ)=p-1 := by omega
    rw [hSC]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp3) (by positivity : (0:ℤ)≤p)]
  obtain ⟨x,hx,ht⟩ := strict_point_of_nonconstant c a ha hc
  obtain ⟨h2,hn⟩ := missing_two h8
  apply many_cycle_edges_strict_of_strict_aggregate S c hS hO hm
  unfold cycleEdges cycleWeightedSum
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_lt_sum
  · intro y _
    have hw := (cycle_weight_bounds S c y).1
    cases hy : c y <;> cases hz : c (y+1) <;> simp [hy] at hw ⊢ <;> exact hw
  · refine ⟨x, mem_univ _, ?_⟩
    have h := edge_weight_strict S c x h2 hn ht
    cases hy : c x <;> simp [hy, ← hx] at h ⊢ <;> exact h

#print axioms many_cycle_edges_strict_three_mod_eight
end PowerPatterns

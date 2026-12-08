module

public import Proofs.Roth.OddPrimeTile

/-! Double counting monochromatic power triples through monochromatic edges
of the prime cycle. -/
@[expose] public section
namespace PowerPatterns
open Finset

def periodColour (p : ℕ) (c : ZMod p → Bool) (n : ℕ) : Bool := c (n : ZMod p)

def positiveSteps (p k : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter (fun r ↦ r^k=1)

private theorem sum_prime_range (q : ℕ) [NeZero q] (g : ZMod q → ℤ) :
    (∑ i ∈ range q, g (i : ZMod q)) = ∑ i : ZMod q, g i := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ g (i : ZMod (q+1)))]
    change (∑ i : Fin (q+1), g (i.val : ZMod (q+1))) = ∑ i : Fin (q+1), g i
    refine sum_congr rfl fun i _ ↦ congrArg g ?_
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt

private def tri {p : ℕ} (c : ZMod p → Bool) (k : ℕ) (d x : ZMod p) : ℤ :=
  if c x=c (x+d) ∧ c x=c (x+d^k) then 1 else 0

theorem prime_period_as_sum {p : ℕ} [NeZero p] (k : ℕ) (c : ZMod p → Bool) :
    periodHits p (monoCell p k (periodColour p c)) =
      ∑ d : ZMod p, ∑ x : ZMod p, (if c x=c (x+d) ∧ c x=c (x+d^k) then (1:ℤ) else 0) := by
  unfold periodHits prefixSum
  have eq (d x:ℕ) : monoCell p k (periodColour p c) d x = tri c k d x := by
    unfold monoCell periodColour tri
    simp [ZMod.natCast_mod]
  simp_rw [eq, sum_prime_range p]
  rw [sum_prime_range p (fun d ↦ ∑ x, tri c k d x)]
  rfl

private def edgeFront {p : ℕ} (c : ZMod p → Bool) (x r : ZMod p) : ℤ :=
  if c x=c (x+1) ∧ c (x+r)=c x then 1 else 0

private def edgeBack {p : ℕ} (c : ZMod p → Bool) (x r : ZMod p) : ℤ :=
  if c x=c (x+1) ∧ c (x+1-r)=c x then 1 else 0

/-- Separate the zero step, and combine the rows r and −r for every positive
Euler sign. Each surviving starting point is an edge of equal colors. -/
theorem prime_edge_count {p k : ℕ} [NeZero p] (hp : p.Prime) (hodd : Odd p)
    (hk : 2*k=p-1) (hkodd : Odd k) (c : ZMod p → Bool) :
    periodHits p (monoCell p k (periodColour p c)) = (p:ℤ) +
      ∑ x : ZMod p, (if c x=c (x+1) then ∑ r ∈ positiveSteps p k,
        ((if c (x+r)=c x then (1:ℤ) else 0)+(if c (x+1-r)=c x then 1 else 0)) else 0) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  obtain ⟨m, hm⟩ := hodd
  let _ : Fact (2<p) := ⟨by omega⟩
  have hkpos : k≠0 := by omega
  have hsign (d : ZMod p) (hd : d≠0) : d^k=1 ∨ d^k= -1 := by
    apply sq_eq_one_iff.mp
    rw [← pow_mul, Nat.mul_comm k 2, hk]
    exact ZMod.pow_card_sub_one_eq_one hd
  let A (r : ZMod p) := if r^k=1 then ∑ x, edgeFront c x r else 0
  let B (r : ZMod p) := if r^k=1 then ∑ x, edgeBack c x r else 0
  have row (d : ZMod p) : (∑ x, tri c k d x) =
      (if d=0 then (p:ℤ) else 0) + A d + B (-d) := by
    by_cases hz : d=0
    · simp [hz,tri,A,B,zero_pow hkpos,ZMod.card]
    rcases hsign d hz with hs|hs
    · have eq (x : ZMod p) : tri c k d x = edgeFront c x d := by
        unfold tri edgeFront
        simp [hs, and_comm, eq_comm]
      simp [A,B,hz,hs,hkodd.neg_pow,ZMod.neg_one_ne_one,eq]
    · have he : (∑ x, tri c k d x) = ∑ x, edgeBack c x (-d) := by
        rw [← Equiv.sum_comp (Equiv.addRight 1) (tri c k d)]
        apply sum_congr rfl
        intro x _
        unfold tri edgeBack
        simp only [Equiv.coe_addRight, hs, add_neg_cancel_right, sub_neg_eq_add]
        by_cases hx : c x=c (x+1)
        · simp [hx,eq_comm]
        · simp [hx,Ne.symm hx]
      simp [A,B,hz,hs,hkodd.neg_pow,ZMod.neg_one_ne_one,he]
  rw [prime_period_as_sum]
  change (∑ d, ∑ x, tri c k d x) = _
  simp_rw [row]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have hneg : (∑ d, B (-d)) = ∑ d, B d := Equiv.sum_comp (Equiv.neg _) B
  rw [hneg, add_assoc]
  change _ + ((∑ r, if r^k=1 then ∑ x, edgeFront c x r else 0) +
    (∑ r, if r^k=1 then ∑ x, edgeBack c x r else 0)) = _
  rw [← sum_filter, ← sum_filter, sum_comm, sum_comm (s:=univ.filter (fun r : ZMod p ↦ r^k=1)),
    ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : c x=c (x+1)
  · simp [h,positiveSteps,edgeFront,edgeBack]
  · simp [h,edgeFront,edgeBack]

theorem positiveSteps_half_card {p k : ℕ} [NeZero p] (hp : p.Prime) (hodd : Odd p)
    (hk : 2*k=p-1) (hkodd : Odd k) : 2*(positiveSteps p k).card+1=p := by
  have he := prime_edge_count hp hodd hk hkodd (fun _ => true)
  simp [periodHits,prefixSum,monoCell,periodColour,ZMod.card] at he
  have hpZ : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hh : (p:ℤ)*(2*((positiveSteps p k).card:ℤ)+1) = p*p := by linarith only [he]
  exact_mod_cast (mul_left_cancel₀ hpZ.ne' hh)

#print axioms positiveSteps_half_card
#print axioms prime_edge_count
end PowerPatterns

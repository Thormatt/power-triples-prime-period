module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp

/-! # Transferring periodic pair counts to intervals

A monochromatic-pair indicator can be given by its values on a square of residues.
The number of allowed starts can decrease with the step. The discrepancy bound
below handles the incomplete periods along both edges of that domain.
-/

@[expose] public section

namespace PowerPatterns

open Finset

/-- Sum of a weight along a prefix of the nonnegative integers. -/
def prefixSum (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, f i

private theorem prefix_succ (f : ℕ → ℤ) (n : ℕ) :
    prefixSum f (n+1) = prefixSum f n + f n := sum_range_succ _ _

private theorem periodic_prefix_upper (q : ℕ) (hq : 0 < q) (f : ℕ → ℤ) (B : ℤ)
    (hf : ∀ i < q, 0 ≤ f i ∧ f i ≤ B) (n : ℕ) :
    (q : ℤ) * prefixSum (fun i ↦ f (i % q)) n ≤
      prefixSum f q * (n : ℤ) + (q : ℤ)^2 * B := by
  have hB : 0 ≤ B := (hf 0 hq).1.trans (hf 0 hq).2
  have hmass : 0 ≤ prefixSum f q :=
    sum_nonneg fun i hi ↦ (hf i (mem_range.mp hi)).1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < q
    · have hsmall : prefixSum (fun i ↦ f (i % q)) n ≤ (n : ℤ) * B := by
        calc
          _ ≤ ∑ _i ∈ range n, B :=
            sum_le_sum fun i _ ↦ (hf _ (Nat.mod_lt i hq)).2
          _ = _ := by simp
      have hnq : (n : ℤ) ≤ q := by exact_mod_cast hn.le
      have hpart := mul_le_mul_of_nonneg_left
        (hsmall.trans (mul_le_mul_of_nonneg_right hnq hB)) (by positivity : 0 ≤ (q : ℤ))
      nlinarith [mul_nonneg hmass (by positivity : 0 ≤ (n : ℤ))]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : q ≤ n)
      have hp := ih m (by omega)
      have he : prefixSum (fun i ↦ f (i % q)) (q+m) =
          prefixSum f q + prefixSum (fun i ↦ f (i % q)) m := by
        unfold prefixSum
        rw [sum_range_add]
        congr 1
        · exact sum_congr rfl fun i hi ↦ by rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
        · simp
      rw [he, Nat.cast_add]
      nlinarith

/-- Abel summation bound for decreasing nonnegative row lengths. -/
private theorem weighted_upper (d : ℕ → ℤ) (W : ℕ → ℤ)
    (hW : Antitone W) (hpos : ∀ n, 0 ≤ W n) (C : ℤ)
    (hd : ∀ n, prefixSum d n ≤ C) (H : ℕ) :
    prefixSum (fun i ↦ d i * W i) H ≤ C * W 0 := by
  have hi (n : ℕ) : prefixSum (fun i ↦ d i * W i) n ≤
      prefixSum d n * W n + C * (W 0 - W n) := by
    induction n with
    | zero => simp [prefixSum]
    | succ n ih =>
      have hg := mul_nonneg (sub_nonneg.mpr (hd (n+1)))
        (sub_nonneg.mpr (hW (Nat.le_succ n)))
      rw [prefix_succ] at hg ⊢
      rw [prefix_succ]
      nlinarith
  have hfinal := mul_le_mul_of_nonneg_right (hd H) (hpos H)
  linarith [hi H]

/-- Number of selected pairs in a monotone row domain using a periodic indicator.
The first argument of the indicator is the step residue, the second the start residue. -/
def intervalHits (q : ℕ) (f : ℕ → ℕ → ℤ) (W : ℕ → ℕ) (H : ℕ) : ℤ :=
  prefixSum (fun y ↦ prefixSum (fun x ↦ f (y % q) (x % q)) (W y)) H

/-- Number of selected pairs on one complete residue square. -/
def periodHits (q : ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  prefixSum (fun y ↦ prefixSum (f y) q) q

theorem intervalHits_upper_weighted (B : ℤ) (q : ℕ) (hq : 0 < q) (f : ℕ → ℕ → ℤ)
    (hf : ∀ y < q, ∀ x < q, 0 ≤ f y x ∧ f y x ≤ B)
    (W : ℕ → ℕ) (hW : Antitone W) (H : ℕ) :
    (q : ℤ)^2 * intervalHits q f W H ≤
      periodHits q f * prefixSum (fun y ↦ (W y : ℤ)) H +
      (q : ℤ)^3 * B * ((H : ℤ) + W 0) := by
  let row := fun y ↦ prefixSum (f y) q
  let mass := periodHits q f
  have hrow (y : ℕ) (hy : y < q) : 0 ≤ row y ∧ row y ≤ (q : ℤ)*B := by
    constructor
    · exact sum_nonneg fun x hx ↦ (hf y hy x (mem_range.mp hx)).1
    · calc
        row y ≤ ∑ _x ∈ range q, B :=
          sum_le_sum fun x hx ↦ (hf y hy x (mem_range.mp hx)).2
        _ = _ := by simp
  let d := fun y ↦ (q : ℤ) * row (y % q) - mass
  have hd (n : ℕ) : prefixSum d n ≤ (q : ℤ)^3 * B := by
    have hh := periodic_prefix_upper q hq row ((q : ℤ)*B) hrow n
    dsimp [d, prefixSum] at *
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at *
    have hm : (∑ i ∈ range q, row i) = mass := rfl
    rw [hm] at hh
    nlinarith
  have hw := weighted_upper d (fun i ↦ (W i : ℤ)) (fun i j hij ↦ by exact Int.ofNat_le.mpr (hW hij))
    (fun i ↦ by positivity) _ hd H
  have hx (y : ℕ) :
      (q : ℤ) * prefixSum (fun x ↦ f (y % q) (x % q)) (W y) ≤
      row (y % q) * (W y : ℤ) + (q : ℤ)^2*B := by
    simpa [row] using periodic_prefix_upper q hq (f (y % q)) B (hf _ (Nat.mod_lt y hq)) (W y)
  have hs := sum_le_sum (s := range H) (fun y _ ↦ hx y)
  simp only [prefixSum, d, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] at hw
  simp only [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  change (q : ℤ)^2 * (∑ y ∈ range H, _) ≤ mass * (∑ y ∈ range H, _) + _
  nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (q : ℤ))]

theorem intervalHits_upper (q : ℕ) (hq : 0 < q) (f : ℕ → ℕ → ℤ)
    (hf : ∀ y < q, ∀ x < q, 0 ≤ f y x ∧ f y x ≤ 1)
    (W : ℕ → ℕ) (hW : Antitone W) (H : ℕ) :
    (q : ℤ)^2 * intervalHits q f W H ≤
      periodHits q f * prefixSum (fun y ↦ (W y : ℤ)) H +
      (q : ℤ)^3 * ((H : ℤ) + W 0) := by
  simpa using intervalHits_upper_weighted 1 q hq f hf W hW H

/-- The permitted starts in `[0,N)` for step `i+2` and endpoint shift `(i+2)^k`. -/
def powerWidth (k N i : ℕ) := N - (i+2)^k

/-- Total admissible parameter pairs. For k ≥ 1, rows with i ≥ N are empty. -/
def powerTotal (k N : ℕ) : ℤ := prefixSum (fun i ↦ (powerWidth k N i : ℤ)) N

theorem powerTotal_large (k m N : ℕ) (hm : m ≤ N) (hN : 2*(m+2)^k ≤ N) :
    (m : ℤ) * N ≤ 2 * powerTotal k N := by
  have hrow (i : ℕ) (hi : i ∈ range m) : (N : ℤ) ≤ 2 * (powerWidth k N i : ℤ) := by
    have hp : (i+2)^k ≤ (m+2)^k := Nat.pow_le_pow_left (by have := mem_range.mp hi; omega) _
    dsimp [powerWidth]
    omega
  have hh := sum_le_sum (s := range m) hrow
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hh
  have hsub : (∑ i ∈ range m, (powerWidth k N i : ℤ)) ≤ powerTotal k N :=
    sum_le_sum_of_subset_of_nonneg (range_mono hm) (by intros; positivity)
  linarith

/-- Two-sided discrepancy for periodic masks on any decreasing row domain. -/
theorem intervalHits_discrepancy (q : ℕ) (hq : 0 < q) (f : ℕ → ℕ → ℤ)
    (hf : ∀ y < q, ∀ x < q, 0 ≤ f y x ∧ f y x ≤ 1)
    (W : ℕ → ℕ) (hW : Antitone W) (H : ℕ) :
    |(q : ℤ)^2 * intervalHits q f W H -
      periodHits q f * prefixSum (fun y ↦ (W y : ℤ)) H| ≤
      (q : ℤ)^3 * ((H : ℤ) + W 0) := by
  have hc := intervalHits_upper q hq (fun y x ↦ 1 - f y x)
    (fun y hy x hx ↦ by obtain ⟨a,b⟩ := hf y hy x hx; omega) W hW H
  have hm : periodHits q (fun y x ↦ 1 - f y x) = (q : ℤ)^2 - periodHits q f := by
    simp [periodHits, prefixSum, sum_sub_distrib, pow_two]
  have hh : intervalHits q (fun y x ↦ 1 - f y x) W H =
      prefixSum (fun i ↦ (W i : ℤ)) H - intervalHits q f W H := by
    simp [intervalHits, prefixSum, sum_sub_distrib]
  rw [hm, hh] at hc
  exact abs_le.mpr ⟨by nlinarith, by linarith [intervalHits_upper q hq f hf W hW H]⟩

/-- For any requested error tolerance 1/A in units of residue pairs, all sufficiently
large intervals meet that tolerance. For k ≥ 2 an indicator evaluated at residues
(x, i+2) gives the monochromatic density of three distinct points. -/
theorem powerHits_converge (q : ℕ) (hq : 0 < q) (f : ℕ → ℕ → ℤ)
    (hf : ∀ y < q, ∀ x < q, 0 ≤ f y x ∧ f y x ≤ 1) (k A : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (A : ℤ) * |(q : ℤ)^2 * intervalHits q f (powerWidth k N) N -
        periodHits q f * powerTotal k N| ≤ powerTotal k N := by
  let m := 4*A*q^3
  refine ⟨max m (2*(m+2)^k), ?_⟩
  intro N hN
  obtain ⟨hm,hp⟩ := max_le_iff.mp hN
  have hl := powerTotal_large k m N hm hp
  have hW : Antitone (powerWidth k N) := by
    intro i j hij
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_left (by omega : i+2 ≤ j+2) _) _
  have h := intervalHits_discrepancy q hq f hf (powerWidth k N) hW N
  have hbound : (powerWidth k N 0 : ℤ) ≤ N := by
    exact_mod_cast Nat.sub_le N ((0+2)^k)
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (A : ℤ))
  change _ * |_ - _ * powerTotal k N| ≤ _ at h'
  dsimp [m] at hl
  nlinarith [mul_nonneg (show 0 ≤ (A : ℤ)*(q : ℤ)^3 by positivity) (sub_nonneg.mpr hbound)]

/-- The interval frequency of a periodic mask tends to its residue-square frequency. -/
theorem powerHits_tendsto (q : ℕ) (hq : 0 < q) (f : ℕ → ℕ → ℤ)
    (hf : ∀ y < q, ∀ x < q, 0 ≤ f y x ∧ f y x ≤ 1) (k : ℕ) :
    Filter.Tendsto
      (fun N ↦ (intervalHits q f (powerWidth k N) N : ℝ) / (powerTotal k N : ℝ))
      Filter.atTop (nhds ((periodHits q f : ℝ) / (q : ℝ)^2)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨A, hA⟩ := exists_nat_gt (1 / ε)
  have hApos : (0 : ℝ) < A := (by positivity : (0:ℝ) < 1/ε).trans hA
  have hscale := (div_lt_iff₀ hε).mp hA
  obtain ⟨N₀, hb⟩ := powerHits_converge q hq f hf k A
  refine ⟨max N₀ (2*3^k+1), ?_⟩
  intro N hN
  obtain ⟨h₀, hsize⟩ := max_le_iff.mp hN
  have hlarge := powerTotal_large k 1 N (by omega) (by simpa using (by omega : 2*3^k ≤ N))
  have ht' : 0 < powerTotal k N := by
    have : (0 : ℤ) < N := by exact_mod_cast (by omega : 0 < N)
    omega
  have ht : (0 : ℝ) < powerTotal k N := by exact_mod_cast ht'
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (1 : ℝ) ≤ (q : ℝ)^2 := by nlinarith
  let M : ℝ := intervalHits q f (powerWidth k N) N
  let T : ℝ := powerTotal k N
  let P : ℝ := periodHits q f
  have hD : (A : ℝ) * |(q : ℝ)^2 * M - P*T| ≤ T := by
    dsimp [M, T, P]
    exact_mod_cast hb N h₀
  have he : M / T - P/(q:ℝ)^2 = ((q:ℝ)^2*M-P*T)/(T*(q:ℝ)^2) := by
    field_simp [show T ≠ 0 from ht.ne', hqpos.ne']
  change dist (M/T) (P/(q:ℝ)^2) < ε
  rw [Real.dist_eq, he, abs_div, abs_of_pos (mul_pos ht (sq_pos_of_pos hqpos))]
  apply (div_lt_iff₀ (mul_pos ht (sq_pos_of_pos hqpos))).2
  calc
    _ ≤ T / A := (le_div_iff₀ hApos).2 (by linarith only [hD])
    _ < ε * T := (div_lt_iff₀ hApos).2 (by nlinarith [mul_pos ht (sub_pos.mpr hscale)])
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hε.le ht.le) (sub_nonneg.mpr hq2)]

/-- Indicator of a genuine monochromatic triple in the q-periodic coloring specified by c.
It is evaluated on unreduced starts and steps. -/
def monoCell (q k : ℕ) (c : ℕ → Bool) (y x : ℕ) : ℤ :=
  if c (x % q) = c ((x+y) % q) ∧ c (x % q) = c ((x+y^k) % q) then 1 else 0

/-- Count of monochromatic triples with x < N and x+(i+2)^k < N.
For k ≥ 2 the three positions are distinct and lie in [0,N). -/
def monoPowerCount (q k N : ℕ) (c : ℕ → Bool) : ℤ :=
  prefixSum (fun i ↦ prefixSum (monoCell q k c (i+2)) (powerWidth k N i)) N

theorem prefix_shift (q : ℕ) (g : ℕ → ℤ) (hg : ∀ y, g (y+q) = g y)
    (s : ℕ) : prefixSum (fun i ↦ g (i+s)) q = prefixSum g q := by
  induction s with
  | zero => simp
  | succ s ih =>
    have eqn := (sum_range_succ (fun i ↦ g (i+s)) q).symm.trans
      (sum_range_succ' (fun i ↦ g (i+s)) q)
    simp only [zero_add, add_comm q s, hg] at eqn
    simp only [prefixSum] at ih ⊢
    have hs : (fun i ↦ g (i+(s+1))) = (fun i ↦ g (i+1+s)) :=
      funext fun i ↦ by congr 1; omega
    rw [hs]
    linarith

/-- The exact interval limit of a periodic two-coloring, expressed using the
unshifted residue square even though degenerate steps 0 and 1 are omitted. -/
theorem monochrome_power_density (q k : ℕ) (hq : 0 < q) (c : ℕ → Bool) :
    Filter.Tendsto (fun N ↦ (monoPowerCount q k N c : ℝ) / (powerTotal k N : ℝ))
      Filter.atTop (nhds ((periodHits q (monoCell q k c) : ℝ) / (q : ℝ)^2)) := by
  let f := fun y x ↦ monoCell q k c (y+2) x
  have hf : ∀ y < q, ∀ x < q, 0 ≤ f y x ∧ f y x ≤ 1 := by
    intros; dsimp [f, monoCell]; split <;> decide
  have periodicCell (x y a b : ℕ) (hx : x % q = a % q) (hy : y % q = b % q) :
      monoCell q k c y x = monoCell q k c b a := by
    have hyk : y^k % q = b^k % q := (show y ≡ b [MOD q] from hy).pow k
    have hx' : x ≡ a [MOD q] := hx
    simp only [monoCell, hx, show (x+y)%q = (a+b)%q from hx'.add hy,
      show (x+y^k)%q = (a+b^k)%q from hx'.add hyk]
  have hcount (N : ℕ) : intervalHits q f (powerWidth k N) N = monoPowerCount q k N c := by
    unfold intervalHits monoPowerCount prefixSum
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦ ?_
    apply periodicCell <;> simp
  have hmass : periodHits q f = periodHits q (monoCell q k c) := by
    apply prefix_shift q (fun y ↦ prefixSum (monoCell q k c y) q) _ 2
    intro y
    refine sum_congr rfl fun x _ ↦ ?_
    apply periodicCell <;> simp
  simpa only [hcount, hmass] using powerHits_tendsto q hq f hf k

#print axioms monochrome_power_density
#print axioms powerHits_tendsto
#print axioms intervalHits_upper
#print axioms powerHits_converge

end PowerPatterns

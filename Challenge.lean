module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Advertised statements

Two-colourings of the integers and the triples `x, x+d, x+d^k` with `d ≥ 2`.
For a prime `p ≥ 5` and `k = (p-1)/2` (so `k ≥ 2` and the three positions are distinct), the statements below say:

* a `p`-periodic colouring has a limiting fraction of monochromatic triples in `[0,N)`;
* that fraction is at least `M(p) = ((3p-1)/2 - χ(2)·∑_{j ≤ (p-1)/2} χ(j)) / p²`,
  where `χ` is the Legendre symbol;
* the colouring that alternates along the least residues `0,1,…,p-1` attains `M(p)`;
* a `p`-periodic colouring attains `M(p)` exactly when it is a translate of that
  alternating colouring, or its colour exchange;
* hence, for every `ε > 0` and every `K`, some prime `p ≡ 3 (mod 4)` gives an odd exponent
  `k = (p-1)/2 > K` and a periodic colouring whose limiting fraction is below `ε`.

Nothing here says what the minimum over *all* colourings of the integers is. That is open.
The minimum is taken inside one class: colourings of period `p` at exponent `(p-1)/2`.
-/

@[expose] public section

namespace PowerPatterns

open Finset

/-- `prefixSum f n = f 0 + f 1 + ⋯ + f (n-1)`. -/
def prefixSum (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, f i

/-- The permitted starts in `[0,N)` for step `i+2` and endpoint shift `(i+2)^k`:
the number of `x` with `x + (i+2)^k < N`. -/
def powerWidth (k N i : ℕ) := N - (i+2)^k

/-- The number of pairs `(x, d)` with `d ≥ 2`, `x ≥ 0` and `x + d^k < N`
(`d = i+2`, and rows with `(i+2)^k ≥ N` are empty). This is the number of triples
`x, x+d, x+d^k` inside `[0,N)`. -/
def powerTotal (k N : ℕ) : ℤ := prefixSum (fun i ↦ (powerWidth k N i : ℤ)) N

/-- The indicator that the triple `x, x+y, x+y^k` is monochromatic in the colouring
`n ↦ c (n % q)`, which has period `q`. It is evaluated on unreduced starts `x` and steps `y`. -/
def monoCell (q k : ℕ) (c : ℕ → Bool) (y x : ℕ) : ℤ :=
  if c (x % q) = c ((x+y) % q) ∧ c (x % q) = c ((x+y^k) % q) then 1 else 0

/-- The number of monochromatic triples `x, x+d, x+d^k` with `d ≥ 2` and `x + d^k < N`
in the colouring `n ↦ c (n % q)`. Here `d = i+2`. For `k ≥ 2` the three positions are
distinct and lie in `[0,N)`. -/
def monoPowerCount (q k N : ℕ) (c : ℕ → Bool) : ℤ :=
  prefixSum (fun i ↦ prefixSum (monoCell q k c (i+2)) (powerWidth k N i)) N

/-- A colouring of `ZMod p` viewed as a `p`-periodic colouring of the integers. -/
def periodColour (p : ℕ) (c : ZMod p → Bool) (n : ℕ) : Bool := c (n : ZMod p)

/-- The colouring that alternates along the least residues: colour `true` on even `n`,
`false` on odd `n`. Used only through `n % p`, so the colouring has period `p`. -/
def alternatingColour (n : ℕ) : Bool := decide (n % 2 = 0)

end PowerPatterns

namespace PowerTriples

open PowerPatterns Finset

/-- **Lower bound.** Every `p`-periodic two-colouring has a limiting fraction `δ` of
monochromatic triples `x, x+d, x+d^k`, `k = (p-1)/2`, and `δ ≥ M(p)`. -/
theorem density_lower_bound (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (c : ZMod p → Bool) :
    ∃ δ : ℝ,
      Filter.Tendsto (fun N ↦ (monoPowerCount p (p/2) N (periodColour p c) : ℝ) /
        (powerTotal (p/2) N : ℝ)) Filter.atTop (nhds δ) ∧
      ((((p : ℤ) + (p/2 : ℕ) - legendreSym p 2 *
        (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) : ℤ) : ℝ) / (p : ℝ)^2) ≤ δ := by
  sorry

/-- **The bound is attained.** The alternating colouring has limiting fraction exactly `M(p)`. -/
theorem alternating_attains (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    Filter.Tendsto
      (fun N ↦ (monoPowerCount p (p/2) N alternatingColour : ℝ) / (powerTotal (p/2) N : ℝ))
      Filter.atTop (nhds ((((p : ℤ) + (p/2 : ℕ) -
        legendreSym p 2 * (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) : ℤ) : ℝ) / (p : ℝ)^2)) := by
  sorry

/-- **The minimizers.** A `p`-periodic colouring `c` whose limiting fraction is `δ` has `δ = M(p)`
exactly when `c` is a translate of the alternating colouring along `0,1,…,p-1`, or the colour
exchange of such a translate. -/
theorem minimizers_density (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (c : ZMod p → Bool) (δ : ℝ)
    (hδ : Filter.Tendsto (fun N ↦ (monoPowerCount p (p/2) N (periodColour p c) : ℝ) /
      (powerTotal (p/2) N : ℝ)) Filter.atTop (nhds δ)) :
    δ = (((p : ℤ) + (p/2 : ℕ) - legendreSym p 2 *
        (∑ j ∈ range (p/2), legendreSym p (j+1 : ℕ)) : ℤ) : ℝ) / (p : ℝ)^2 ↔
      ∃ s : ZMod p, ∃ b : Bool, ∀ x : ZMod p,
        c (s + x) = if b then alternatingColour x.val else !(alternatingColour x.val) := by
  sorry

/-- **Sparse odd degrees.** For every tolerance `ε > 0` and every `K`, there is a prime
`p ≡ 3 (mod 4)` whose exponent `k = (p-1)/2 > K` is odd, such that the alternating colouring
has limiting fraction `δ < ε` of monochromatic triples `x, x+d, x+d^k`. -/
theorem sparse_odd_powers (ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ k = p/2 ∧ K < k ∧ 2 ≤ k ∧ Odd k ∧
      ∃ δ : ℝ, δ < ε ∧
        Filter.Tendsto (fun N ↦ (monoPowerCount p k N alternatingColour : ℝ) / (powerTotal k N : ℝ))
          Filter.atTop (nhds δ) := by
  sorry

end PowerTriples

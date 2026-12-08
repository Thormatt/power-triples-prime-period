# Optimal prime-period colourings for power triples

A Lean 4 / Mathlib proof of an exact extremal result about two-colourings of the integers and
the triples `x, x+d, x+d^k` (`x ≥ 0`, `d ≥ 2`, `x + d^k < N`).

**Result.** Let `p ≥ 5` be prime and `k = (p-1)/2`. Every two-colouring of period `p` has a
limiting fraction of monochromatic triples, and that fraction is at least

```
M(p) = ( (3p-1)/2 − χ(2) · Σ_{j=1}^{(p-1)/2} χ(j) ) / p² ,      χ = Legendre symbol mod p.
```

(For `p ≡ 1 (mod 4)` the character sum is `0`, so `M(p) = (3p-1)/(2p²)`.) The colouring that
alternates along the least residues `0, 1, …, p-1` attains `M(p)`, and the colourings that attain it
are exactly its translates and their colour exchanges (`2p` of them; the count is the theorem
`PowerPatterns.odd_prime_minimizer_card` in the development, outside the Challenge). For primes
`p ≡ 1 (mod 4)` there is an exact identity for every colouring,
`2(T − p) = (a − b)² + (p − 2)·m`, with `a, b` the colour-class sizes and `m` the number of agreeing
cyclic edges (see `NOTE.md`).
Since `M(p) < 2/p`, arbitrarily sparse odd exponents occur: for every `ε > 0` and `K` there is a
prime `p ≡ 3 (mod 4)` with odd `k = (p-1)/2 > K` and a periodic colouring whose limiting fraction is
below `ε`.

| p | k | M(p) |
| ---: | ---: | ---: |
| 5 | 2 | 7/25 |
| 7 | 3 | 9/49 |
| 11 | 5 | 19/121 |
| 13 | 6 | 19/169 |
| 17 | 8 | 25/289 |
| 19 | 9 | 31/361 |
| 23 | 11 | 31/529 |

**What this is not.** The minimum is taken inside one class: colourings of period `p` at the single
exponent `(p-1)/2`. The minimum over all colourings of an integer interval is not determined and
remains open. The ingredients (Euler's criterion, a quadratic Jacobi sum, the Paley tournament's
overlap counts, a short exact count) are classical; this is a narrow exact result, not a solution of a
named open problem. `p = 3` (`k = 1`, where `x+d` and `x+d^k` coincide) is not covered by the interval
statements.

**Why it might matter.** For each fixed `k` the forced fraction of monochromatic triples is positive, and
this gives the exact best periodic colouring at exponent `(p-1)/2`, with value below `2/p`: the forced
fraction cannot be bounded below uniformly in the exponent. The audience is people working on Ramsey
multiplicity of polynomial patterns and on quadratic-residue colourings. See `NOTE.md`, "Research context".

## What is here

| Path | Contents |
| --- | --- |
| `Challenge.lean` | The four advertised statements and the definitions they use, with `sorry` for the proofs (four deliberate placeholders). This is the part to audit. |
| `Solution.lean` | The same four theorems, proved from the development below, with no `sorry`. |
| `Proofs/Roth/` | The 19-module proof development (about 2,160 lines): 14 modules for `p ≡ 3 (mod 4)` and 5 (`OneModFour*`) for `p ≡ 1 (mod 4)` and the unified statement. |
| `comparator.json` | Declarations that `lake comparator` matches between Challenge and Solution. |
| `NOTE.md` | The informal argument, the examples, provenance and review. |
| `formalization.yaml` | Provenance, authorship, automation and review metadata. |
| `repro/` | Independent checkers (Python and C) and their outputs. |

## Verification status (2026-12-08)

* `lake build` succeeds. The proof development and `Solution.lean` contain no `sorry` and no `axiom`;
  the theorems depend only on `propext`, `Classical.choice`, `Quot.sound`. `Challenge.lean` contains
  four deliberate `sorry` placeholders, the advertised statements.
* `lake comparator` (Lean kernel, nanoda and con-ron, run on macOS with `--inadvisably-no-sandbox`
  and the bundled kernels) reports "Your solution is okay!" in about one minute.
* Python and C checks outside Lean: the alternating colouring's count equals the formula for all 86
  primes `p ≡ 3 (mod 4)` up to 1000; the integer-interval limit at very large `N`; an exhaustive search
  over all two-colourings for every odd prime `p ≤ 31` (the minimum count equals `p²·M(p)` and there
  are exactly `2p` minimizers each); and, for `p ≡ 1 (mod 4)`, the exact identity over all `2^p`
  colourings at `p = 5, 13, 17, 29` (it fails at `p = 7, 11`, as it should).
* **Not checked:** the conversion of `M(p)` to class numbers in `NOTE.md` is a quoted identity. No human
  has reviewed the mathematics. The Challenge/Solution layer was written after the first independent review
  and has been read once by a second agent (wording corrections applied).
* **Priority is not confirmed.** Searches found no source stating this minimum, but they were limited, and
  the `p ≡ 1 (mod 4)` extension had no separate search. Nobody has been contacted.
* **Palomar:** not submitted. Nothing here is registered or endorsed by any registry.

## How this was made

The Lean development and informal argument were written by AI agents (Codex, GPT-6.2 Astra) and
re-checked independently by another (Claude Sonnet 5.5, via Claude Code), under the direction of the
repository owner. An earlier internal review by Claude Fable 5.2 supplied the alternating construction.
The extension to `p ≡ 1 (mod 4)` started from a numerical observation by Claude and was proved by Codex.
See `formalization.yaml` for the details.

## Reproduce

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
python3 repro/check.py 499               # Python check of the formula and small exhaustive minima
python3 repro/verify_n3.py 1000          # second, independent check, including integer-interval counts
python3 repro/check_n4_counts.py         # counts behind the p = 1 mod 4 case
cc -O2 -o repro/exh2 repro/exh2.c && repro/exh2 17      # exhaustive minimum over all 2-colourings of Z_17
cc -O2 -o repro/ident repro/ident.c && repro/ident 13   # the exact identity over all 2-colourings of Z_13
./scripts/verify-comparator.sh           # needs Linux and bubblewrap; on macOS use
                                         # lake comparator --config <file> --inadvisably-no-sandbox
```

Pinned to Lean `v4.36.0` and Mathlib `v4.36.0`.

## Licence

Apache-2.0. Cited papers and dependencies keep their own licences.

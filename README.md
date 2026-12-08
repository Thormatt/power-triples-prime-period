# Optimal prime-period colourings for power triples

A Lean 4 / Mathlib proof of an exact extremal result about two-colourings of the integers and
the triples `x, x+d, x+d^k` (`x ≥ 0`, `d ≥ 2`, `x + d^k < N`).

**Result.** Let `p ≡ 3 (mod 4)` be prime and `k = (p-1)/2`. Every two-colouring of period `p` has a
limiting fraction of monochromatic triples, and that fraction is at least

```
M(p) = ( (3p-1)/2 − χ(2) · Σ_{j=1}^{(p-1)/2} χ(j) ) / p² ,      χ = Legendre symbol mod p.
```

The colouring that alternates along the least residues `0, 1, …, p-1` attains `M(p)`, and the
colourings that attain it are exactly its translates and their colour exchanges (`2p` of them).
Since `M(p) < 2/p`, arbitrarily sparse odd exponents occur: for every `ε > 0` and `K` there is such a
`p` with odd `k = (p-1)/2 > K` and a periodic colouring whose limiting fraction is below `ε`.

| p | k | M(p) |
| ---: | ---: | ---: |
| 7 | 3 | 9/49 |
| 11 | 5 | 19/121 |
| 19 | 9 | 31/361 |
| 23 | 11 | 31/529 |
| 59 | 29 | 97/3481 |

**What this is not.** The minimum is taken inside one class: colourings of period `p` at the single
exponent `(p-1)/2`. The minimum over all colourings of an integer interval is not determined and
remains open. The ingredients (Euler's criterion, a quadratic Jacobi sum, the Paley tournament's
overlap counts) are classical; this is a narrow exact result, not a solution of a named open problem.

## What is here

| Path | Contents |
| --- | --- |
| `Challenge.lean` | The four advertised statements and the definitions they use, with `sorry` for the proofs. This is the part to audit. |
| `Solution.lean` | The same four theorems, proved from the development below. |
| `Proofs/Roth/` | The 14-module proof development (about 1,500 lines). |
| `comparator.json` | Declarations that `lake comparator` matches between Challenge and Solution. |
| `NOTE.md` | The informal argument, the examples, provenance and review. |
| `formalization.yaml` | Provenance, authorship, automation and review metadata. |
| `repro/` | Independent checkers (Python and C) and their outputs. |

## Verification status (2026-12-08)

* `lake build` succeeds; no `sorry`, no `axiom`; the theorems depend only on `propext`,
  `Classical.choice`, `Quot.sound`.
* `lake comparator` (Lean kernel, nanoda and con-ron, run on macOS with `--inadvisably-no-sandbox`
  and the bundled kernels) reports "Your solution is okay!" in about 77 seconds.
* Python and C checks outside Lean: the bound for all 86 primes `p ≡ 3 (mod 4)` up to 1000, the
  integer-interval limit at very large `N`, and an exhaustive search over all two-colourings for
  `p = 3, 7, 11, 19, 23, 31` (minimum equals `M(p)`, exactly `2p` minimizers each).
* **Not checked:** the conversion of `M(p)` to class numbers in `NOTE.md` is a quoted identity. No human has
  reviewed the mathematics. The Challenge/Solution layer was written after the independent review.
* **Priority is not confirmed.** Searches found no source stating this minimum, but they were limited.
  Nobody has been contacted.
* **Palomar:** not submitted. Nothing here is registered or endorsed by any registry.

## How this was made

The Lean development and informal argument were written by AI agents (Codex, GPT-6.2 Astra) and
re-checked independently by another (Claude Sonnet 5.5, via Claude Code), under the direction of the
repository owner. An earlier internal review by Claude Fable 5.2 supplied the alternating construction.
See `formalization.yaml` for the details.

## Reproduce

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
python3 repro/check.py 499               # Python check of the formula and small exhaustive minima
python3 repro/verify_n3.py 1000          # second, independent check, including integer-interval counts
cc -O2 -o repro/exh repro/exh.c && repro/exh 23   # exhaustive minimum over all 2-colourings of Z_23
./scripts/verify-comparator.sh           # needs Linux and bubblewrap; on macOS use
                                         # lake comparator --config <file> --inadvisably-no-sandbox
```

Pinned to Lean `v4.36.0` and Mathlib `v4.36.0`.

## Licence

Apache-2.0. Cited papers and dependencies keep their own licences.

# The optimal prime-period coloring at half the Fermat exponent

Let $p\ge5$ be a prime and set $k=(p-1)/2$. Color the least residues $0,1,\ldots,p-1$ alternately and repeat the word. This coloring minimizes the limiting fraction of monochromatic triples $(x,x+d,x+d^k)$ over every two-coloring of period $p$, and the only minimizers are its translates and their color exchanges ($2p$ colorings). Here $x\ge0$, $d\ge2$ and $x+d^k<N$. The result determines a minimum within one specified period for each prime. The minimum over unrestricted integer colorings remains open.

Writing $\chi$ for the Legendre symbol modulo $p$, the minimum equals
$$
M(p)=\frac{1}{p^2}\left(\frac{3p-1}{2}-\chi(2)\sum_{j=1}^{(p-1)/2}\chi(j)\right).
$$
For $p\equiv1\pmod4$ the character sum is $0$ and $M(p)=(3p-1)/(2p^2)$. For $p\equiv3\pmod4$ it is a class-number term. In particular arbitrarily large odd degrees $k=(p-1)/2$ with $p\equiv3\pmod4$ have limiting fractions below any prescribed positive tolerance. Each limit in interval length uses one fixed exponent and coloring.

The proof has two parts. **Primes $p\equiv3\pmod4$** use an edge double-counting with Paley-tournament overlap counts and an inequality (sections below). **Primes $p\equiv1\pmod4$** have an exact identity for *every* colouring, given in the section after the equality cases. The prime $p=3$ ($k=1$, where $x+d$ and $x+d^k$ coincide) is not part of the interval statements.

## Counting the alternating coloring

*In this section and the next (up to the equality cases), $p\equiv3\pmod4$.*

A periodic coloring has limiting monochromatic fraction $T/p^2$, where $T$ counts the pairs $(x,d)$ in the full residue square for which the three colors agree. The interval transfer counts genuine integer triples even when vertices coincide after reduction modulo $p$. In particular, the row $d\equiv0\pmod p$ contributes $p$ cells. [Interval transfer](Proofs/Roth/IntervalTransfer.lean)

For nonzero $d$, Euler's criterion gives $d^k=\chi(d)=\pm1$ in the field. The two endpoints at distance one agree only on the wraparound edge. For a square $d$ the only possible start is $p-1$ and it works precisely when $d$ is odd. For a nonsquare the only possible start is $0$ and it works precisely when $d$ is even. Negation pairs the odd squares with the even nonsquares since $\chi(-1)=-1$. Among the $(p-1)/2$ even positive residues, the excess of squares over nonsquares is $\chi(2)\sum_{j=1}^{(p-1)/2}\chi(j)$. Subtracting this excess from the number of even residues therefore gives exactly $T-p$. In particular $T\le 2p-1$. Taking arbitrarily large primes $p\equiv3\pmod4$ gives the odd-degree sparsity assertion. [Exact tile count](Proofs/Roth/OddPrimeExcess.lean) · [Odd-degree sparsity](Proofs/Roth/OddPrimeDensity.lean)

## Why the alternating coloring attains the minimum

Write $R$ for the nonzero quadratic residues and $w(z)=1_R(z)+1_R(1-z)$. A monochromatic edge starting at $x$ means $c(x)=c(x+1)$. Pair the steps $r$ and $-r$ for every $r\in R$. For each monochromatic edge, the two third positions in this pair are $x+r$ and $x+1-r$. Thus $T-p$ is the sum, over monochromatic edges $x$, of $w(z)$ over displacements $z$ with $c(x+z)=c(x)$. [Edge identity](Proofs/Roth/OddPrimeEdges.lean)

The number of displacements of weight two is $(p-3)/4$. Indeed, expanding $(1+\chi(z))(1+\chi(1-z))$ over $z\ne0,1$ gives $p-3$, using the quadratic Jacobi sum $\sum_z\chi(z)\chi(1-z)=-\chi(-1)=1$. The total weight is $p-1$, so $(p+1)/4$ displacements have weight zero. An edge of a color occurring $a$ times therefore contributes between $a-(p+1)/4$ and $a+(p-3)/4$. These displacement multiplicities also occur as the parameters of the Paley tournament. [Lean overlap count](Proofs/Roth/OddPrimeOverlap.lean) · [Babai, exercise 4.8](https://www.people.cs.uchicago.edu/~laci/HANDOUTS/paley.pdf#page=4)

Let the two color classes have sizes $a,b$, and let $e_a,e_b$ count their monochromatic edges. Around a cycle, the number of transitions from the first color to the second equals the number back. Hence $e_a-e_b=a-b$. The number $m=e_a+e_b$ of monochromatic edges is odd, since every color change has a matching return and the cycle has odd length. If $m=1$, the entire word is forced after choosing the position and color of that edge. All these words have the same count as the alternating word, by translation and color exchange.

For $m\ge3$, the edge bounds give
$$
T-p\ \ge\ e_a a+e_b b-m(p+1)/4
       =m(p-1)/4+(a-b)^2/2
       \ \ge\ (3p-1)/4 .
$$
Here $a-b$ is odd, so its square is at least one. In the alternating word, the sole monochromatic edge has the majority color, which occurs $(p+1)/2$ times. Its contribution is at most $(p+1)/2+(p-3)/4=(3p-1)/4$. This proves optimality, including the case where the two inequalities meet. [Lean minimum theorem](Proofs/Roth/OddPrimeOptimal.lean)

### Equality cases

If $p\equiv7\pmod8$, the threshold $(3p-1)/4$ is odd. The alternating word contributes twice the number of odd squares to $T-p$, an even number, so it lies strictly below the threshold.

If $p\equiv3\pmod8$, both $2$ and $-1$ are nonsquares, hence $w(2)=0$. In any nonconstant word with an agreeing edge, take the final agreeing edge in a run of at least two equal colors. Its third vertex, at displacement $2$, has the opposite color. At least one of the zero-weight positions is therefore outside the edge's color class. For this edge the lower bound improves from $a-(p+1)/4$ to $a-(p+1)/4+1$. Every nonconstant word with at least three agreeing edges lies strictly above the threshold. A constant word has $T=p^2$.

Thus equality with the minimum holds exactly when there is one agreeing edge. Its position and its color determine the word, giving $2p$ labeled minimizers on the prime cycle. [Lean characterization](Proofs/Roth/OddPrimeMinimizers.lean)

## Primes congruent to 1 modulo 4: an exact identity

Let $p\equiv1\pmod4$. Let $a,b$ be the sizes of the two colour classes, $m$ the number of agreeing cyclic edges ($c(x)=c(x+1)$), and $T$ the number of pairs $(d,x)$ in the full residue square with $c(x)=c(x+d)=c(x+d^k)$. Then, for **every** colouring,
$$
2(T-p)=(a-b)^2+(p-2)\,m .
$$

*Proof.* Put $C(t)=\#\{x:c(x)=c(x+t)\}$. Then $C(0)=p$, $C(1)=m$, $C(-t)=C(t)$, and $\sum_t C(t)=a^2+b^2$. For binary colours, twice the indicator that three vertices agree equals the sum of the three pair-agreement indicators minus one. For $d\ne0$ put $s=d^k$; by Euler's criterion $s=\chi(d)=\pm1$, and $(-d)^k=s$ as well because $-1$ is a square. So for fixed $d\ne0$, twice its row count is $C(d)+C(s)+C(d-s)-p$. Sum over $d\ne0$: the first terms give $a^2+b^2-p$, the second give $(p-1)m$, and, pairing $d$ with $-d$ and using $\{d-s,d+s\}=\{d-1,d+1\}$, the third give $a^2+b^2-m$. The row $d=0$ contributes $p$ cells. With $a+b=p$ this is the identity. $\square$

Both $a-b$ and $m$ are odd: $p$ is odd, and around an odd cycle the number of colour changes is even. So $(a-b)^2\ge1$ and $m\ge1$, hence $T\ge p+(p-1)/2=(3p-1)/2$. Equality forces $|a-b|=1$ and $m=1$. A single agreeing edge fixes the word once its position and colour are given, and that word is alternating. This gives the $2p$ minimizers, with no split modulo 8 and no special case at $p=5$. The alternating word has $m=1$, $|a-b|=1$, so it attains the bound. [Exact count](Proofs/Roth/OneModFourCount.lean) · [Equality cases](Proofs/Roth/OneModFourMinimizers.lean) · [Half-sum identity](Proofs/Roth/OneModFourCharacter.lean) · [Unified interval theorem](Proofs/Roth/OneModFourDensity.lean)

The edge double-counting of the previous sections also extends to $p\equiv1\pmod4$ with a mixed weight $w(z)=1_R(z)+1_U(z-1)$ ($U$ the nonsquares) and the undirected Paley overlap counts $(p-3-2\chi(t))/4$; this is formalized in [`OneModFourEdges.lean`](Proofs/Roth/OneModFourEdges.lean) and [`OneModFourCharacter.lean`](Proofs/Roth/OneModFourCharacter.lean) but the exact identity above is the shorter route.

## Class numbers and checked examples

For $p>3$ Dirichlet's classical quadratic-excess identity gives $\sum_{j=1}^{(p-1)/2}\chi(j)=(2-\chi(2))h(-p)$, where $h(-p)$ is the class number of $\mathbb Q(\sqrt{-p})$. Substitution yields the minimum tile count $(3p-1)/2+3h(-p)$ for $p\equiv3\pmod8$ and $(3p-1)/2-h(-p)$ for $p\equiv7\pmod8$. The character-sum expression is formalized in Lean. The conversion to class numbers here invokes the published identity. [Petrov and Sun, Lemma 4.1(i)](https://arxiv.org/pdf/1907.12981#page=8)

| Period $p$ | Exponent $k$ | Minimum limiting fraction |
| ---: | ---: | ---: |
| 5 | 2 | $7/25$ |
| 7 | 3 | $9/49$ |
| 11 | 5 | $19/121$ |
| 13 | 6 | $19/169$ |
| 17 | 8 | $25/289$ |
| 19 | 9 | $31/361$ |
| 23 | 11 | $31/529$ |
| 59 | 29 | $97/3481$ |

The independent checker evaluates powers directly and compares the tile counts with reduced binary quadratic forms. Its exhaustive mode tests every labeled coloring for $p=3,7,11,19$. [Checker](repro/check.py)

## Research context

For each fixed $k$, every two-colouring of a long enough interval contains monochromatic configurations $x,x+d,x+d^k$. This follows from the polynomial extensions of van der Waerden's and Szemerédi's theorems of Bergelson and Leibman (with $d\ge2$, by applying them to the polynomials $2t$ and $(2t)^k$). How many such triples a colouring must contain is a Ramsey multiplicity question, of the kind studied for linear equations (for example Dong, Mani, Pham and Tidor, arXiv:2410.13758) and, for fixed polynomial patterns over finite fields, by Peluse (arXiv:1802.02200). Independent random colours give the fraction $1/4$.

What is determined here: for each prime $p\ge5$ and $k=(p-1)/2$, the best $p$-periodic colouring, its exact fraction $M(p)$, and all its optimizers. The fraction is of order $1/p$ (always below $2/p$). So the least possible fraction for the exponent $k=(p-1)/2$ is at most $M(p)<2/p=O(1/k)$: the forced proportion of monochromatic triples cannot be bounded below uniformly in the exponent. The optimizer is the alternating colouring, which ties the question to quadratic residues, the Paley graph and class numbers.

Who might care: researchers on Ramsey multiplicity of non-linear and polynomial patterns, and on arithmetic colourings built from quadratic residues. What is missing: the minimum over all colourings of an interval, a lower bound of the same order for colourings that are not periodic, and any statement for exponents other than $(p-1)/2$. None of these is claimed.

## Provenance and review

**Origin.** The alternating colouring and the bound below $2/p$ for exponents divisible by $(p-1)/2$ come from an earlier internal review by Claude Fable 5.2 (not published). The exact minimum within period $p$, the lower bound and the classification of the minimizers are the new content here, proved in Lean by Codex (GPT-6.2 Astra): first for $p\equiv3\pmod4$, then, after a numerical observation by Claude Sonnet 5.5 that the same statement held at $p=5,13,17,29$, for $p\equiv1\pmod4$ by the exact identity above. The statement was written for this project. The character-sum, Paley-tournament and class-number ingredients are classical (see the links above); the combination is not claimed to be deep.

**Scope.** This is an exact result inside one class: colourings of period $p$ at exponent $(p-1)/2$, for each prime $p\ge5$. It says nothing about the minimum over all colourings of an integer interval, which is open.

**Priority.** Not confirmed. Searches by both agents (web and arXiv-indexed, with different wording) found no source stating this minimum or its minimizers. Coverage was limited: Claude's arXiv tool failed during its search, so arXiv was reached only through general web search, and no MathOverflow, Zenodo or GitHub page turned up. The search was done for the case $p\equiv3\pmod4$; the extension to $p\equiv1\pmod4$ had no separate search. No author has been contacted.

**Review.** No human review. Codex wrote the proofs and rebuilt them, replaying targeted exports through Lean's kernel and lean4lean. Claude Sonnet 5.5 re-checked independently on 2026-12-08: it typechecked every module, compared each Lean statement with the prose claim, reproduced the formula for the alternating colouring at all 86 primes $p\equiv3\pmod4$ with $7\le p\le1000$ and the interval limit at very large $N$ with its own code, and ran an exhaustive search over all two-colourings for every odd prime $p\le31$ (every minimum equals the formula and has exactly $2p$ minimizers). For $p\equiv1\pmod4$ it re-derived the exact identity by hand, verified it over all $2^p$ colourings at $p=5,13,17,29$ (and found it false at $p=7,11$, as it should be), and checked the intermediate counts for the 37 primes $p\equiv1\pmod4$ below 400. The class-number conversion is a quoted identity and was not checked. The `Challenge.lean` and `Solution.lean` layer was written after the first review; Codex read it (read-only) and its wording corrections are applied here. It has been checked by `lake build` and `lake comparator`.

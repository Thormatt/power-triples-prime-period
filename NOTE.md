# The optimal prime-period coloring for odd half-prime exponents

Let $p\ge7$ be a prime congruent to $3$ modulo $4$ and set $k=(p-1)/2$. Color the least residues $0,1,\ldots,p-1$ alternately and repeat the word. The only minimizers are its translates and their color exchanges. This coloring minimizes the limiting fraction of monochromatic triples $(x,x+d,x+d^k)$ over every two-coloring of period $p$. Here $x\ge0$, $d\ge2$ and $x+d^k<N$. The result determines a minimum within one specified period for each exponent. The minimum over unrestricted integer colorings remains open.

Writing $\chi$ for the Legendre symbol modulo $p$, the minimum equals
$$
\frac{1}{p^2}\left(\frac{3p-1}{2}-\chi(2)\sum_{j=1}^{(p-1)/2}\chi(j)\right).
$$
In particular arbitrarily large odd degrees have limiting fractions below any prescribed positive tolerance. Each limit in interval length uses one fixed exponent and coloring. The finite formula and optimality argument also hold for $p=3$, where $k=1$ has coinciding positions. We exclude that case from the statement about genuine triples.

## Counting the alternating coloring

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

## Class numbers and checked examples

For $p>3$ Dirichlet's classical quadratic-excess identity gives $\sum_{j=1}^{(p-1)/2}\chi(j)=(2-\chi(2))h(-p)$, where $h(-p)$ is the class number of $\mathbb Q(\sqrt{-p})$. Substitution yields the minimum tile count $(3p-1)/2+3h(-p)$ for $p\equiv3\pmod8$ and $(3p-1)/2-h(-p)$ for $p\equiv7\pmod8$. The character-sum expression is formalized in Lean. The conversion to class numbers here invokes the published identity. [Petrov and Sun, Lemma 4.1(i)](https://arxiv.org/pdf/1907.12981#page=8)

| Period $p$ | Exponent $k$ | Minimum limiting fraction |
| ---: | ---: | ---: |
| 7 | 3 | $9/49$ |
| 11 | 5 | $19/121$ |
| 19 | 9 | $31/361$ |
| 23 | 11 | $31/529$ |
| 59 | 29 | $97/3481$ |

The independent checker evaluates powers directly and compares the tile counts with reduced binary quadratic forms. Its exhaustive mode tests every labeled coloring for $p=3,7,11,19$. [Checker](repro/check.py)

## Provenance and review

**Origin.** The alternating colouring and the bound below $2/p$ for exponents divisible by $(p-1)/2$ come from an earlier internal review by Claude Fable 5.2 (not published). The exact minimum over all colourings of period $p$, the lower bound and the classification of the minimizers are the new content here, proved in Lean by Codex (GPT-6.2 Astra). The statement was written for this project. The character-sum, Paley-tournament and class-number ingredients are classical (see the links above); the combination is not claimed to be deep.

**Scope.** This is an exact result inside one class: colourings of period $p$ at exponent $(p-1)/2$. It says nothing about the minimum over all colourings of an integer interval, which is open.

**Priority.** Not confirmed. Searches by both agents (web and arXiv-indexed, with different wording) found no source stating this minimum or its minimizers. Coverage was limited: Claude's arXiv tool failed during its search, so arXiv was reached only through general web search, and no MathOverflow, Zenodo or GitHub page turned up. No author has been contacted.

**Review.** No human review. Codex wrote the proofs and rebuilt them, replaying a targeted export through Lean's kernel and lean4lean. Claude Sonnet 5.5 then re-checked independently on 2026-12-08: it typechecked every module, compared each Lean statement with the prose claim, reproduced the formula and the interval limit with its own code, and ran an exhaustive search over all two-colourings for $p=3,7,11,19,23,31$ (every minimum equals the formula and has exactly $2p$ minimizers). The class-number conversion is a quoted identity and was not checked. The `Challenge.lean` and `Solution.lean` layer, including the proof of `PowerTriples.minimizers_density`, was written after that review and has been checked only by `lake build` and `lake comparator`.

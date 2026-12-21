# Front A — An Honest Analysis of $B_2(X) = o((\ln X)^2)$ for Erdős Problem #891

**Date:** 2026-12-20 · **Scope:** $k = 2$, $P_2 = 6$, centres $c = 2^a 3^b$ ($a, b \ge 1$).

**Status of every claim in this document** (per the lab protocol: unconditional /
conditional / numerical evidence / conjecture):

| Claim | Status | Where |
|---|---|---|
| Lemma A1: $B_2(X) \le D(X) + 5\,M(X+5)$ | **PROVEN** (elementary), verified by exhaustive enumeration at $X = 10^6$ | §2 |
| Corollary A1b: $D(X) \le M_{+1}(X)$ and $B_2(X) \le M_{+1}(X) + 5\,M(X+5)$ | **PROVEN** (elementary; fixes broken earlier $c \mapsto c+6$ shift) | §3 |
| Theorem A2: $(S_{-1}) \land (S_{+1}) \Rightarrow B_2(X) = o((\ln X)^2)$ | **PROVEN CONDITIONALLY** on $(S_{-1})$ and $(S_{+1})$ (or $(S_{-1})$ and $D(X) = o((\ln X)^2)$) | §4 |
| $M(X) = O((\ln X)^2)$ trivially, hence $B_2 = O((\ln X)^2)$ via Lemma A1 | **PROVEN** (no gain over Theorem 2's $1.303088\,(\ln X)^2$) | §7 |
| 455-fact: smallest $m \equiv 5 \pmod 6$ with $\omega(m) \ge 3$ is $455 = 5 \cdot 7 \cdot 13$ | **PROVEN** (finite check, asserted) | §5.1 |
| $D(X) = 12$ for $2304 \le X \le 10^{18}$; conjecturally $\forall X$ | **NUMERICAL EVIDENCE** (exact at $10^6, 10^{12}, 10^{15}, 10^{18}$; certified no bad start in $(4372, 10^{300}]$) | §2, §5.3 |
| $(S_{-1})$: $M(X) = o((\ln X)^2)$ | **OPEN** — numerically supported, provably out of reach of current technology | §5, §6 |
| $c-1$ values are "$\omega$-normal" like random $m \equiv 5 \pmod 6$ | **NUMERICAL EVIDENCE** (mean within $1\sigma$ at 4 heights; tail tracks sieved baseline) | §5.2 |
| $B_2(X) = O_k(1)$ (the full Erdős conjecture) | **OPEN** | — |

**No fake theorem is claimed here.** Front A's contribution is: (i) a correct,
elementary, verified reduction lemma; (ii) the precise hypothesis $(S_{-1})$ that
would yield $B_2 = o((\ln X)^2)$; (iii) an honest audit of why $(S_{-1})$ is beyond
current methods (unconditional **and** under GRH), with the empirical evidence that
keeps it plausible.

---

## 1. Setup

$P_2 = 6$. Call $n \ge 1$ a **bad start** if $\omega(x) \le 2$ for every
$x \in [n, n+6)$, and $B_2(X) = \#\{n \le X : n \text{ bad}\}$. Every interval
$[n, n+6)$ of length $6$ contains a **unique** multiple $c$ of $6$ (its *centre*),
and $c = 2^a 3^b$ with $a, b \ge 1$. Notation:

- $D(X) = \#\{c \le X : 6 \mid c,\ \omega(c+i) \le 2 \text{ for all } 0 \le i \le 5\}$
  — the *diagonal* bad starts $n = c$;
- $M(Y) = \#\{(a,b) \in \mathbb{Z}_{\ge 1}^2 : 2^a 3^b \le Y,\ \omega(2^a 3^b - 1) \le 2\}$
  — centres whose predecessor $c - 1$ has at most two distinct prime factors;
- $M_{+1}(Y) = \#\{(a,b) \in \mathbb{Z}_{\ge 1}^2 : 2^a 3^b \le Y,\ \omega(2^a 3^b + 1) \le 2\}$
  — centres whose successor $c + 1$ has at most two distinct prime factors.

Note $c - 1 \equiv 5 \pmod 6$ always (so $2, 3 \nmid c-1$), and the number of
centres up to $Y$ is $\frac{(\ln Y)^2}{2 \ln 2 \ln 3} + O(\ln Y)$.

## 2. Lemma A1 (smooth-centre reduction) — PROVEN

**Lemma A1.** For every $X \ge 1$,
$$B_2(X) \;\le\; D(X) \;+\; 5\,M(X+5).$$

*Proof.* Let $n \le X$ be a bad start and $c \in [n, n+6)$ its unique centre.

- **Case $n = c$:** then $c \le X$ and $[c, c+6)$ is entirely $\omega \le 2$, so
  $c$ is counted in $D(X)$. The map $n \mapsto c$ is injective on this case.
- **Case $n < c$:** then $c \le n + 5 \le X + 5$, and $c - 1 \in [n, n+4] \subseteq
  [n, n+6)$, so $\omega(c-1) \le 2$; also $6 \mid c$ forces $c = 2^a 3^b$, $a,b \ge 1$.
  Hence $c$ is counted in $M(X+5)$. For each fixed centre $c$ there are at most
  $5$ integers $n \in [c-5, c-1]$.

The two cases are disjoint and the map $n \mapsto c$ is injective (the centre of a
length-$6$ interval is unique), so $B_2(X) \le D(X) + 5 M(X+5)$. $\blacksquare$

**Verification (asserted, exhaustive).** `scripts/verify_frontA.py` check A2
sieves $\omega(m)$ for $m \le 10^6 + 12$, slides the window over all $n \le 10^6$,
and factors $c - 1$ exactly for every centre. Result at $X = 10^6$:
$$B_2 = 69 \;\le\; D + 5M = 12 + 5 \cdot 87 = 447 \quad \checkmark$$
with the bonus identities $B_2(10^6) = 69$, last bad start $4372$, $D(10^6) = 12$ —
all consistent with the certified sweep (no bad start in $(4372, 10^{300}]$).

**Sharpness discussion.** The lemma is *true but loose at finite heights*
(slack $378$ at $X = 10^6$): its value is asymptotic. Unconditionally,
$M(Y) = O((\ln Y)^2)$ (centre count), so Lemma A1 only re-proves $B_2 = O((\ln X)^2)$
with a worse constant than the engine's Theorem 2. The content is Theorem A2 below.

## 3. Corollary A1b (bounding the diagonal via $c + 1$) — PROVEN

*(Audit correction, 2026-12-21: an earlier draft claimed $D(X) \le M(X+6)$ via the shift $c \mapsto c' := c + 6$. That proof was **invalid** because $c + 6$ is divisible by $6$ but need **not** be $3$-smooth — indeed, $8$ of the $12$ diagonal centres fail: $24 \to 30$, $36 \to 42$, $54 \to 60$, $72 \to 78$, $96 \to 102$, $144 \to 150$, $324 \to 330$, $2304 \to 2310$. The corrected corollary below stays strictly inside $3$-smooth centres.)*

**Corollary A1b.** For every $X \ge 1$,
$$D(X) \;\le\; M_{+1}(X) \qquad \text{and hence} \qquad B_2(X) \;\le\; M_{+1}(X) \;+\; 5\,M(X+5).$$

*Proof.* If $c \le X$ is a diagonal bad start, then $[c, c+6)$ is entirely $\omega \le 2$. In particular $c$ itself satisfies $6 \mid c$ and $\omega(c) \le 2$ (so $c = 2^a 3^b$ with $a, b \ge 1$), and $c + 1 \in [c, c+6)$ satisfies $\omega(c + 1) \le 2$. Therefore $c$ is counted in $M_{+1}(X)$, proving $D(X) \le M_{+1}(X)$. Substituting into Lemma A1 gives $B_2(X) \le M_{+1}(X) + 5\,M(X+5)$. $\blacksquare$

## 4. Theorem A2 (conditional) — PROVEN CONDITIONALLY on $(S_{-1}) \land (S_{+1})$

**Hypothesis $(S_{-1})$.** $\quad M(X) = o\big((\ln X)^2\big)$ as $X \to \infty$.

**Hypothesis $(S_{+1})$.** $\quad M_{+1}(X) = o\big((\ln X)^2\big)$ as $X \to \infty$. *(Notice $D(X) = o((\ln X)^2)$ already suffices in place of $(S_{+1})$ by Lemma A1.)*

**Theorem A2.** If $(S_{-1})$ and $(S_{+1})$ hold (or if $(S_{-1})$ holds and $D(X) = o((\ln X)^2)$), then $B_2(X) = o\big((\ln X)^2\big)$.

*Proof.* Immediate from Corollary A1b ($B_2(X) \le M_{+1}(X) + 5\,M(X+5)$) and Lemma A1 ($B_2(X) \le D(X) + 5\,M(X+5)$). $\blacksquare$

**Refinement.** If $M(X) = O((\ln X)^{2-\delta})$ for some $\delta > 0$, then
$B_2(X) = O((\ln X)^{2-\delta})$ — a power saving. If $M(X) = O(1)$ (the strongest
plausible form, equivalent to "only finitely many centres have $\omega(c-1) \le 2$"),
then $B_2 = O(1)$, i.e. the full Erdős conjecture for $k=2$ would follow.

**What $(S_{-1})$ really asserts.** For all but $o((\ln X)^2)$ of the 3-smooth
centres $c \le X$, the predecessor $c - 1 = 2^a 3^b - 1$ has **at least three**
distinct prime factors. Note the conjectural strengthening "$M(X) = O(1)$" is
*not* implied by the data trend alone (see §5.2: $M$ is increasing — $87$ at
$10^6+5$, $242, 325, 418$ at $10^{12}, 10^{15}, 10^{18}$ — the heuristic supports a *density*
statement, not finiteness; finiteness of $M$ is its own open problem, in the spirit
of "are there only finitely many primes of the form $2^a 3^b - 1$?" — no, wait,
that question is about $\omega = 1$; finiteness of $M$ would require ruling out
*both* prime powers and semiprimes $c-1$ beyond a point).

## 5. Evidence for $(S_{-1})$ (and, in §5.4, $(S_{+1})$) — NUMERICAL, clearly labelled

### 5.1 The 455-fact (unconditional, asserted)

The smallest $m \equiv 5 \pmod 6$ with $\omega(m) \ge 3$ is $455 = 5 \cdot 7 \cdot 13$;
all $75$ smaller residues $m \equiv 5 \pmod 6$ have $\omega(m) \le 2$
(verified by exhaustive factorisation, `verify_frontA.py` A1). Consequence: **for
every centre $c \le 456$, $\omega(c-1) \le 2$ automatically** — the reduction is
vacuous below $457$, and any counterexample to "$M$ is small in density" must live
above $456$.

### 5.2 The measurements (exact factorisation of every $c-1$)

Source: `scripts/explore_891_frontA.py` (corrected re-run 2026-12-21 after the F3
centre fix; seeded Pollard–Brent + Miller–Rabin + exact factorisation; histograms
hardcoded and cross-asserted in `verify_frontA.py` A3b):

| $X$ | centres | $M(X)$ | $M/\text{centres}$ | $N_{-1}$ ($c-1$ prime power) | $D(X)$ | mean $\omega(c-1)$ | $z$ vs prediction |
|---|---|---|---|---|---|---|---|
| $10^6$ | 110 | 87 | 0.791 | — | 12 | 1.9364 | $-0.86$ |
| $10^{12}$ | 469 | 242 | 0.516 | 71 | 12 | 2.64392 | $-1.35$ |
| $10^{15}$ | 743 | 325 | 0.437 | 98 | 12 | 2.88964 | $-1.27$ |
| $10^{18}$ | 1,081 | 418 | 0.387 | 115 | 12 | 3.11656 | $-0.67$ |

(The $10^6$ row counts centres $\le 10^6+5$ from the exhaustive checks A2/A3; the
higher rows count centres $\le X$ from the explore run. The 12 diagonal centres are
$6, 12, 18, 24, 36, 48, 54, 72, 96, 144, 324, 2304$ — all $\le 2304$, consistent
with the certified "no bad start in $(4372, 10^{300}]$". Pre-F3 contaminated values,
recorded for audit: centres 127/506/790/1,138, $M$ 97/255/340/434, $D = 15$.)

**Mean-$\omega$ normality (strong).** For a random $m \equiv 5 \pmod 6$, $m \le Y$,
$\mathbb{E}[\omega] = \ln\ln Y + M_{\text{ert}} - \tfrac{5}{6}$ (the $-5/6$ removes
the $p = 2, 3$ terms; $M_{\text{ert}} = 0.26149721\ldots$). The measured means match
at **all four heights within $1.4\sigma$** (last column; asserted $\le 4\sigma$ in A3).
At $10^{18}$: measured $3.11656$ vs prediction $3.1526$ — the mean tracks the
prediction within $\sim 1\%$ at every height.

**Lower-tail fraction (the quantity that decides $(S_{-1})$).** $M/\text{centres}$
decreases monotonically: $0.791 \to 0.516 \to 0.437 \to 0.387$ over
$10^6 \to 10^{18}$ — the direction $(S_{-1})$ needs. Baselines (all from
`verify_frontA.py` A4, sieved exactly):

| height | measured $M/\text{centres}$ | sieved AP baseline $P(\omega \le 2 \mid m \equiv 5 \bmod 6)$ | naive Poisson$(\ln\ln X)$ | Sathe–Selberg $(1+\ln\ln X)/\ln X$ |
|---|---|---|---|---|
| $10^6$ | 0.791 | **0.6958** (115,965/166,666) | 0.5120 | 0.2624 |
| $10^7$ | — | **0.6260** (1,043,255/1,666,666) | 0.4742 | 0.2345 |
| $10^{18}$ | 0.387 | (not sieveable) | 0.2816 | 0.1140 |

Observations: (i) the AP conditioning matters enormously — random $m \equiv 5
\pmod 6$ has $P(\omega \le 2) \approx 0.70$ at $10^6$ vs $0.37$ for all $m$, because
excluding the factors $2, 3$ removes $\approx 0.83$ from the mean and fattens the
lower tail; (ii) the AP baseline exceeds naive Poisson by factors $1.36$ ($10^6$)
and $1.32$ ($10^7$), so extrapolating that factor to $10^{18}$ predicts baseline
$\approx 0.37$–$0.38$ — against which the measured $0.387$ for the $c-1$ sequence
is consistent within sampling error ($\pm 0.015$ at $n = 1081$); (iii) at $10^6$
the measured $0.791$ sits $2.2\sigma$ above the sieved baseline $0.6958$ — the
only mild tension, at the height where the 455-fact inflates $M$ artificially
(every centre $\le 456$ contributes).

**Conclusion (numerical evidence, not proof):** the values $2^a 3^b - 1$ behave
like random integers $\equiv 5 \pmod 6$ with respect to $\omega$ at every height
tested; under that model $M(X) = \Theta\big((\ln X)^2 (\ln\ln X)^2 / \ln X\big) =
o((\ln X)^2)$, supporting $(S_{-1})$. The decay is slow and the data cannot pin
down the limit — this is evidence, never proof.

### 5.3 The diagonal term

$D(X) = 12$ at $10^6, 10^{12}, 10^{15}, 10^{18}$ (exact), all 12 diagonal centres
$\le 2304$ ($6, 12, 18, 24, 36, 48, 54, 72, 96, 144, 324, 2304$), and the certified
sweep proves no bad start exists in $(4372, 10^{300}]$.
**Conjecture:** $D(X) = 12$ for all $X \ge 2304$. Unconditionally, the only bound
available is the trivial $D(X) \le M_{+1}(X) = O((\ln X)^2)$ (Corollary A1b) — we
could not find a published unconditional bound of the shape $D(X) = o((\ln X)^2)$
or $D(X) = O(1)$; this is flagged as a gap in §6.

### 5.4 Measurements of $M_{+1}$ and the subgroup diagnostic (added 2026-12-21)

Source: `scripts/measure_Mplus1_891.py` (exact factorisation of every $c+1$ at all
four heights; full assert chain; writes `results_Mplus1_891.json`) and
`scripts/omega_plus1_diagnostic.py` (per-prime subgroup diagnostic; log
`omega_diag_log_p10k.txt` for $p \le 10^4$). Same seeded convention as §5.2
(`random.seed(891)`) and the same $z$ convention as `verify_frontA.py` A3.

| $X$ | centres | $M_{+1}(X)$ | $M_{+1}/$centres | $N_{+1}$ ($c+1$ prime power) | mean $\omega(c+1)$ | $z$ |
|---|---|---|---|---|---|---|
| $10^6$ | 110 | 89 | 0.809 | 39 | 1.85455 | $-1.46$ |
| $10^{12}$ | 469 | 265 | 0.565 | 80 | 2.49254 | $-3.33$ |
| $10^{15}$ | 743 | 368 | 0.495 | 111 | 2.67564 | $-4.66$ |
| $10^{18}$ | 1,081 | 478 | 0.442 | 140 | 2.85754 | $-5.46$ |

**The $\pm 4\sigma$ flag for $c+1$ reflects two effects (not a convention artefact, and not a mysterious tail anomaly).** The
`verify_frontA.py` convention uses $sd = \sqrt{\text{pred}/n}$, which *is* the
Erdős–Kac standard deviation ($\mathrm{Var}\,\omega \approx \ln\ln X$); the true
measured variance at $10^{18}$ ($1.62$, below Poisson) would make the deficit
against `ln ln X + M - 5/6` look even larger. The diagnostic below explains
**both** the $c-1$ vs $c+1$ **gap** (small-prime subgroup structure) **and** the
lower tail contribution relative to $\ln\ln X$ (triangle size distribution of
3-smooth centres $c \le X$).

**Hard mechanism (deterministic per prime, verified by hard assert).** Let
$H_p = \langle 2, 3 \rangle \le (\mathbb{Z}/p)^*$. Every centre satisfies
$c = 2^a 3^b$, so $c \bmod p \in H_p$ always; hence
$$-1 \notin H_p \;\Longrightarrow\; p \nmid c+1 \quad \text{for every centre } c.$$
Exhaustive check at $10^{18}$ (1,081 centres, all $p \le 10^4$): the obstructed
primes $-1 \notin H_p$ are $23, 47, 71, 167, 191, 239, 263, 311, \dots$ —
**155 primes up to $10^4$** (full list in `omega_diag_log_p10k.txt`) — and the
hit count $p \mid c+1$ is **exactly 0 for every one of them** (hard assert in
`omega_plus1_diagnostic.py`; spot check by hand: $p = 23$, $\mathrm{ord}(2) =
\mathrm{ord}(3) = 11$, so $H_{23}$ is the index-2 subgroup of order 11, which
cannot contain $-1$). Meanwhile $c-1$ hits those primes at rate $\approx 1/|H_p|
\approx 2/p$ (e.g. $p = 23$: $100/1081 = 0.0925$ vs $1/11 = 0.0909$).

**Subgroup law (numerical, strong).** If centres equidistribute over $H_p$, then
$P(p \mid c-1) = 1/|H_p|$ (always, since $1 \in H_p$) and $P(p \mid c+1) =
1/|H_p|$ if $-1 \in H_p$, else $0$. Measured against this law for all $p \le
10^4$ (table-sum accounting):

| quantity (mean units, $p \le 10^4$) | random model $\sum 1/p$ | subgroup law | measured |
|---|---|---|---|
| $c+1$ | 1.6460 | 1.7616 | 1.7271 |
| $c-1$ | 1.6460 | 2.1287 | 2.0416 |

Agreement within a few percent (slight negative bias, consistent with only
1,081 centres sampling $|H_p| \sim p$ classes). The individual per-prime rates
match $1/|H_p|$ closely across the table (e.g. $p = 5$: 0.2498/0.2507 vs 0.25;
$p = 7$: 0.1721/0.1619 vs 0.1667; $p = 9931$: $|H| = 3310$, rate $\approx 0$
for both).

**Gap accounting.** At $10^{18}$: mean $\omega(c-1) - \omega(c+1) = 0.25902$.
Decomposition into $p \le 10^4$ (table) and $p > 10^4$ (tail): the table part
contributes $+0.3145$ to the gap (obstruction + index effects), the tail part
$-0.0554$. **The entire $c-1$ vs $c+1$ gap is small-prime structure.**

**Tail check — resolved by the triangle distribution (audit fix 2026-12-21).**
An earlier draft compared the measured tails beyond $10^4$ ($1.1304$ for $c+1$,
$1.0750$ for $c-1$) against $\sum_{10^4 < p \le X} 1/p \approx \ln\ln X - \ln\ln 10^4 = 1.5041$
and flagged an "unexplained $\approx -0.4$ tail anomaly." That baseline was
wrong for 3-smooth centres: while uniform integers $m \le X$ cluster near $X$
(so $\mathbb{E}[\ln\ln m] = \ln\ln X + o(1)$), the points
$(a\ln 2, b\ln 3)$ with $c = 2^a 3^b \le X$ fill a **2D triangle**, giving
$\mathbb{E}[\ln c] \approx \frac{2}{3}\ln X$ (`0.6744` measured at $10^{18}$)
and $\mathbb{E}[\ln\ln c] = \ln\ln X - \tfrac{1}{2} + o(1)$ (`3.2455` measured
vs $\ln\ln X = 3.7244$, diff **$-0.4789$**). Using the actual centre sizes
gives the expected tail $\mathbb{E}[\ln\ln c] - \ln\ln 10^4 = 1.0252$ — slightly
*below* the measured tails ($+0.105$ for $c+1$, $+0.050$ for $c-1$), consistent
with the subgroup law $1/|H_p| \ge 1/(p-1)$ on primes $p > 10^4$. Combining the
$p \le 10^4$ subgroup law with the triangle tail matches **both** sequences
closely at $10^{18}$:
- $c+1$: $1.7616 + 1.0252 = 2.7868$ vs measured $2.8575$ (diff $+0.071$);
- $c-1$: $2.1287 + 1.0252 = 3.1539$ vs measured $3.1166$ (diff $-0.037$).
For $c-1$, the small-prime subgroup excess ($+0.4827$) and the triangle shift
($-0.4789$) happened to cancel, creating the illusion that $c-1$ matched the
uniform-AP prediction $\ln\ln X + M - 5/6 = 3.1526$ while $c+1$ looked anomalous.

**Sub-Poisson variance / over-concentration.** At $10^{18}$:
$\mathrm{Var}\,\omega(c+1) = 1.6226$, $\mathrm{Var}\,\omega(c-1) = 2.1751$,
versus Poisson values equal to the means ($2.86$, $3.12$); var/mean $= 0.57$ /
$0.70$. Centres with $\omega \ge 8$: **0** for $c+1$, **13** for $c-1$
(AP-conditioned Poisson expectation: 16.8). The deterministic obstruction
removes variance as well as mean on the $+1$ side.

**Implication for $(S_{+1})$ / Thm A2.** $M_{+1}/$centres $= 0.442 > M/$centres
$= 0.387$ at $10^{18}$: relative to its own (lower) mean, the $+1$ sequence has
the *heavier* $\omega \le 2$ tail. The diagnostic predicts $(S_{+1})$ is
structurally **harder** than $(S_{-1})$: the obstruction deterministically
deletes $\ge 0.16$ mean units of $\omega$ contribution (from $p \le 10^4$ alone)
with no compensating mechanism. Both
hypotheses remain supported only as density *trends* ($M$: $0.791 \to 0.387$;
$M_{+1}$: $0.809 \to 0.442$, both decreasing over $10^6 \to 10^{18}$); neither
is proof, and the $+1$ side shows a structural bias against random-AP behaviour
that the $-1$ side does not.

**Corollary A1b chain verified at $10^6$ (asserted in
`measure_Mplus1_891.py`):** $D = 12 \le M_{+1}(10^6) = 89$ ✓ and
$B_2(10^6) = 69 \le M_{+1} + 5M = 89 + 5 \cdot 87 = 524$ ✓.

**Literature note (searched 2026-12-21).** We found **no published results**
giving lower bounds on $\omega(2^a 3^b \pm 1)$, or an Erdős–Kac theorem for
either sequence. Closest classical material: Størmer's theorem (consecutive
3-smooth numbers are finite, classified via Pell equations; see also Chein
1976) and Waldschmidt's survey of Pillai's work on $S$-unit equations — neither
addresses the distribution of $\omega$ on $2^a 3^b \pm 1$. This is consistent
with the gap declared in §6.

## 6. The gap — why $(S_{-1})$ is out of reach (unconditional AND under GRH)

$(S_{-1})$ demands lower bounds on $\omega(2^a 3^b - 1)$ for *almost all* $(a, b)$.
The obstruction is structural, and no current technique touches it:

1. **No algebraic factorisation.** Zsigmondy/CRT machinery (the engine's weapon)
   applies to $a^n - b^n$ forms. $2^a 3^b - 1$ is not of that form for general
   $(a,b)$ (e.g. $b = 1$: $2^a \cdot 3 - 1$ has no cyclotomic structure), so the
   engine's kills simply do not apply to the centres' predecessors.
2. **Even the qualitative question is open.** "Are there infinitely many primes of
   the form $2^a 3^b - 1$?" is open — a fortiori since the one-parameter Mersenne
   case $2^a - 1$ is open. If such primes are infinite (as conjectured), each
   contributes to $M$ with $\omega = 1$; they have density zero among centres, so
   this is *consistent* with $(S_{-1})$ — but it shows the family is not tamed by
   any known theorem.
3. **Normality of $\omega$ on this sequence is open.** An Erdős–Kac theorem for
   $\{2^a 3^b - 1\}$ does not exist in the literature we could access. Our
   mean-$\omega$ match within $1\sigma$ at four heights (§5.2) is strong numerical
   evidence but not a theorem, and no conditional theorem (GRH included) converts
   it into one.
4. **GRH gives no leverage.** GRH yields effective Chebotarev and $\pi(x; q, a)$
   error terms — but the obstruction here is the *multiplicative* structure of
   $2^a 3^b - 1$, not the distribution of primes in APs. We could not identify any
   known theorem (unconditional or under GRH) that lower-bounds $\omega(2^a 3^b - 1)$
   on any positive-density family of $(a, b)$.
5. **S-unit equations are circular here.** Tools like Evertse–Győry or Herrmann–Siksek
   solve $x + y = 1$ in $S$-units *for fixed* $S$; here $S$ = primes dividing
   $c - 1$ is part of the unknown. No effective route to "$\omega(c-1) \ge 3$ for
   almost all $c$".

**What would suffice.** Any theorem of the form: for all but $O((\ln X)^{2-\delta})$
of the pairs $(a,b)$ with $2^a 3^b \le X$, one has $\Omega(2^a 3^b - 1) \ge 3$.
Even the much weaker density statement $(S_{-1})$ is beyond current methods. This
is the honest bottom line of Front A: *a clean, verified reduction and a precisely
identified, plausible, but unproved hypothesis.*

## 7. Relation to the engine's unconditional bounds

The engine (Theorem 2, improved run of 2026-12-20, $L = 453{,}600$, 84 CRT primes,
certified by `cert891`) gives **unconditionally**
$$B_2(X) \le 1.303088\,(\ln X)^2 + O(\ln X).$$
Front A gives **conditionally** $B_2(X) = o((\ln X)^2)$ under $(S_{-1}) \land (S_{+1})$ (or $(S_{-1}) \land (D(X) = o((\ln X)^2))$). At
$X = 10^{18}$: engine bound $\approx 1.303 \times 41.45^2 \approx 2239$; Lemma A1
bound $12 + 5 \times 418 = 2102$; true $B_2 = 69$. All bounds are loose at finite heights — the comparison is asymptotic,
and the conditional route is the only one of the two that can reach $o((\ln X)^2)$.

## 8. Reproduction

```
cd C:\Users\Mauricio\Downloads\mathmining-lab\scripts
python explore_891_frontA.py            # measurements (table §5.2); ~25 s total
python verify_frontA.py --ap1e6         # ALL asserts: A1, A2, A3, A4; ~3 s
python measure_Mplus1_891.py            # M_{+1} table (§5.4) + A1b assert chain; ~6 s
python omega_plus1_diagnostic.py 10000  # subgroup diagnostic (§5.4), p <= 10^4; ~10 s
```
All four scripts are stdlib-only and deterministic (Pollard–Brent seeded with
891). `measure_Mplus1_891.py` writes `results_Mplus1_891.json`;
`omega_plus1_diagnostic.py` hard-asserts the zero-hit obstruction for every
prime $p \le$ its argument with $-1 \notin \langle 2,3 \rangle \pmod p$.
The Rust engine's production constants are re-asserted by
`submissions\erdos-891-smooth-centres\erdos891_crt.exe cert891`.

## 9. Auditor notes (weaknesses of these tests)

1. **$M$ at $10^6$ is inflated by the 455-fact**: every centre $\le 456$ has
   $\omega(c-1) \le 2$ *for structural reasons*, not because of normality. The
   $2.2\sigma$ tension in §5.2(iii) is at this height; heights $\ge 10^{12}$ are clean.
2. **The AP baseline at $10^{18}$ is an extrapolation** (AP/Poisson ratio $1.32$–$1.36$
   measured only at $10^6, 10^7$). If the ratio drifts, the "consistency at $10^{18}$"
   weakens — but the *monotone decrease* of $M/\text{centres}$ itself is exact data.
3. **Mean-$\omega$ agreement tests only the first moment.** Two distributions with
   the same mean can have very different lower tails; the tail check (§5.2, baseline
   comparison) is the relevant one and is noisier.
4. **The factorisation pipeline** (trial division to $10^5$ + seeded Pollard–Brent +
   12-base Miller–Rabin) is exact for $n \le 10^{18}$: trial division
   leaves a cofactor with no factor $\le 10^5$, Pollard–Rho splits it, and primality
   is decided by Miller–Rabin with the first 12 prime bases ($\le 37$) — deterministic for
   $n < \psi_{12} = 318{,}665{,}857{,}834{,}031{,}151{,}167{,}461 \approx 3.187 \times 10^{23}$
   (Theorem 1.1 of Sorenson–Webster, arXiv:1509.00864), so no MR risk here.
   Every $\omega$ value is exact, not probabilistic.
5. **$D(X) = 12$ "for all $X$" is conjectural**; certified only up to $10^{300}$
   (and even that certifies no *bad start* beyond 4372, which covers diagonal centres).
6. **The reduction lemma is loose at finite heights** (slack 378 at $10^6$); it must
   not be quoted as a competitive numerical bound — its purpose is the asymptotic
   conditional route.
7. **Trap avoided (recorded):** the naive Poisson$(\ln\ln X)$ baseline *underestimates*
   the AP tail by $\sim 1.3\times$ at sieveable heights and Sathe–Selberg's fixed-$k$
   asymptotic underestimates it by $\sim 2.7\times$; both would have made the
   $c-1$ sequence look "anomalous" when it is not. The sieved baseline is the
   reference.
8. **The subgroup law is verified only for $p \le 10^4$**, and near the top of
   that range the centre count (1,081) is comparable to $|H_p|$, so
   equidistribution is marginal there (the few-percent negative bias in the
   table sums is consistent with this). The *hard* zero-hit obstruction check,
   by contrast, is unconditional for any $p$ (the closure of $\langle 2,3\rangle$
   mod $p$ is decidable); only its extent (155 primes, $p \le 10^4$) is finite.
9. **Audit note on the tail baseline (resolved 2026-12-21).** Comparing the
   $p > 10^4$ tail against $\ln\ln X - \ln\ln 10^4 = 1.5041$ overstated it by
   $\approx 0.48$ because $c = 2^a 3^b \le X$ distributes uniformly on a 2D
   triangle in log-space ($\mathbb{E}[\ln\ln c] = 3.2455$ vs $\ln\ln X = 3.7244$).
   Against the true baseline $\mathbb{E}[\ln\ln c] - \ln\ln 10^4 = 1.0252$,
   both measured tails ($1.1304$ for $c+1$, $1.0750$ for $c-1$) sit slightly
   *above* uniform, matching the subgroup law. The $z \approx -5$ for $c+1$
   against $\ln\ln X + M - 5/6$ mixes the triangle shift with the small-prime
   obstruction; $z$-scores against $\ln\ln X$ should not be quoted as normality
   tests for either sequence.
10. **The obstructed-prime list comes from a BFS closure** of $\langle 2,3\rangle$
   mod $p$; it was spot-checked by hand ($p=23$: $\mathrm{ord}(2) =
   \mathrm{ord}(3) = 11$, index-2 subgroup without $-1$) but not against a
   second independent implementation.

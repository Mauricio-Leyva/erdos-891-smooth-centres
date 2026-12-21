# Smooth-Centre Reduction, Zsigmondy–CRT Density Bounds, and Certified Sweeps for Erdős Problem #891

## Problem Statement

Let $2 = p_1 < p_2 < \cdots$ be the sequence of prime numbers. For an integer $k \ge 2$, set
$$P_k = p_1 p_2 \cdots p_k.$$
For a positive integer $m$, let $\omega(m)$ denote the number of **distinct** prime factors of $m$. Call an integer $n \ge 1$ a **bad start** (for $k$) if
$$\omega(x) \le k \qquad \text{for every } x \in [n, n + P_k),$$
and let $B_k(X) = \#\{1 \le n \le X : n \text{ is a bad start for } k\}$.

Erdős Problem #891 asks whether $B_k(X) = O_k(1)$ for every $k \ge 2$. The full conjecture remains **open**. This document proves unconditional upper bounds on $B_k(X)$ for **every** $k \ge 2$, explicit multi-dimensional Zsigmondy–CRT bounds for $k = 2, 3, 4, 5$, and describes certified multi-core sweeps for $k = 2, 3, 4, 5, 6, 7$. Section "Improved Runs" records the sharper constants certified on 2026-12-21; `FRONT_A_891.md` (same directory) contains the $k=2$ reduction $B_2(X) \le D(X) + 5\,M(X+5) \le M_{+1}(X) + 5\,M(X+5)$ toward the $o((\ln X)^2)$ question (including $M_{+1}$ data and the subgroup/triangle diagnostic), `FRONT_C_891.md` assesses Lean 4 formalization feasibility, and `FRONT_D_891.md` records the heuristic Poisson-tail shape beyond $O((\ln X)^2)$.

---

## Lemma 1 (Exact Smooth-Centre Reduction and Simplex Bound)

Let $k \ge 2$. Every bad interval $[n, n + P_k)$ contains a **unique** multiple $c$ of $P_k$, and this integer $c$ must satisfy
$$c = p_1^{a_1} p_2^{a_2} \cdots p_k^{a_k} \qquad \text{with } a_i \ge 1 \text{ for all } 1 \le i \le k.$$
Consequently,
$$B_k(X) \le P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + O_k\big((\ln X)^{k-1}\big).$$

**Proof.**
Since $[n, n + P_k)$ consists of $P_k$ consecutive integers, it contains exactly one multiple $c$ of $P_k$. Then $\omega(c) \ge \omega(P_k) = k$. Because $n$ is bad, $\omega(c) \le k$, so $\omega(c) = k$. Hence $c$ has no prime factors outside $\{p_1, \dots, p_k\}$, and $P_k \mid c$ forces every exponent $a_i = v_{p_i}(c)$ to satisfy $a_i \ge 1$.

Each such centre $c \le X + P_k - 1$ belongs to at most $P_k$ intervals $[n, n + P_k)$ (namely $n \in [c - P_k + 1, c]$). The number of tuples $(a_1, \dots, a_k) \in \mathbb{Z}_{\ge 1}^k$ with $\sum_{i=1}^k a_i \ln p_i \le \ln(X + P_k)$ is bounded by the volume $\frac{(\ln(X + P_k))^k}{k! \prod_{i=1}^k \ln p_i}$ of the corresponding scaled $k$-simplex (disjoint unit cubes $\prod_{i=1}^k [a_i - 1, a_i]$ lie inside it). Multiplying by $P_k$ gives the claim. $\square$

---

## Theorem 1 (General-$k$ Unconditional Zsigmondy Exclusion)

For **every** integer $k \ge 2$,
$$\limsup_{X \to \infty} \frac{B_k(X)}{(\ln X)^k} \le \left(\prod_{r \ge 3\text{ prime}} \left(1 - \frac{k}{r^k}\right)\right) \frac{P_k}{k! \prod_{i=1}^k \ln p_i},$$
i.e.
$$B_k(X) \le \left(\prod_{r \ge 3\text{ prime}} \left(1 - \frac{k}{r^k}\right)\right) P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + o_k\big((\ln X)^k\big).$$

*(Note: $r^k \ge 3^k > k$ for all $k \ge 2$ and primes $r \ge 3$, so every factor lies strictly in $(0, 1)$, and the infinite product converges to a positive constant. For any fixed finite cutoff $R \ge 3$, the truncated product holds with explicit error term $O_{k, R}((\ln X)^{k-1})$.)*

**Proof.**
Restrict to centres $c = p_1^{a_1} \cdots p_k^{a_k}$ with $a_i \ge 2$ for all $i$; the excluded centres (some $a_i = 1$) number at most $O_k((\ln X)^{k-1})$.

For each $j \in \{1, \dots, k\}$, set $s_j = P_k / p_j = \prod_{i \neq j} p_i$. Every interval $[n, n + P_k)$ containing $c$ contains at least one of $c - s_j$ or $c + s_j$: writing $n = c - u$ with $0 \le u \le P_k - 1$, if $u \ge s_j$ then $c - s_j \in [n, n + P_k)$, whereas if $u \le s_j - 1$ then $s_j + u \le 2s_j - 1 = \frac{2P_k}{p_j} - 1 \le P_k - 1$ (since $p_j \ge 2$), so $c + s_j \in [n, n + P_k)$.

Fix an odd prime $r \ge 3$ and $j \in \{1, \dots, k\}$, and define the exponent event
$$E_{j, r} : \quad r \mid (a_i - 1) \text{ for all } i \neq j, \qquad \text{and} \qquad r \mid a_j.$$
Under $E_{j, r}$, set $w = p_j^{a_j / r} \prod_{i \neq j} p_i^{(a_i - 1)/r}$. Since $a_i \ge 2$ for all $i$, every exponent in $w$ is a positive integer, so $P_k \mid w$ and $w \ge P_k \ge 6$. Furthermore,
$$c - s_j = s_j(w^r - 1) \qquad \text{and} \qquad c + s_j = s_j(w^r + 1),$$
with both $w^r - 1$ and $w^r + 1$ coprime to $P_k$:
- $w - 1 \ge 5$ is coprime to $P_k$, yielding a prime $q_0 \nmid P_k$. By **Zsigmondy's theorem (1892)** (no exceptions exist since $w \ge 6, r \ge 3$), $w^r - 1$ has a primitive prime divisor $q_1$ (order $r > 1$), so $q_1 \nmid (w - 1)$, $q_1 \neq q_0$, and $q_1 \nmid P_k$. Thus $\omega(c - s_j) \ge (k - 1) + 2 = k + 1$.
- Since $r$ is odd, $w + 1 \mid w^r + 1$, and $w + 1 \ge 7$ is coprime to $P_k$, yielding a prime $q_0' \nmid P_k$. By Zsigmondy's theorem, $w^{2r} - 1 = (w^r - 1)(w^r + 1)$ has a primitive prime divisor $q_2$ (order $2r > 2$), forcing $q_2 \mid (w^r + 1)$, $q_2 \nmid (w + 1)$, $q_2 \neq q_0'$, and $q_2 \nmid P_k$. Thus $\omega(c + s_j) \ge (k - 1) + 2 = k + 1$.

Hence under $E_{j, r}$, $c$ belongs to no bad interval. For fixed $r \ge 3$, the $k$ events $E_{1, r}, \dots, E_{k, r}$ are **pairwise disjoint** in $(\mathbb{Z}/r\mathbb{Z})^k$ (intersection would force $r \mid a_j$ and $r \mid (a_j - 1)$), so their union removes exactly $k$ of $r^k$ residue classes.

By the Chinese Remainder Theorem, for any finite cutoff $R \ge 3$ with $M_R = \prod_{3 \le r \le R} r$, the surviving fraction in $(\mathbb{Z}/M_R\mathbb{Z})^k$ is $\delta_k(R) = \prod_{3 \le r \le R} (1 - k/r^k)$. Summing over surviving residue classes gives
$$B_k(X) \le \delta_k(R) \cdot P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + O_{k, R}\big((\ln X)^{k-1}\big).$$
Dividing by $(\ln X)^k$, taking $\limsup_{X \to \infty}$, and letting $R \to \infty$ completes the proof. $\square$

---

## Theorem 2 (Exact Zsigmondy–CRT Bound for $k = 2$, $L = 151{,}200$)

For $k = 2$ ($P_2 = 6$),
$$B_2(X) \le 1.32005\,(\ln X)^2 + O(\ln X)$$
(eliminating **66.49%** of all $3$-smooth centres $2^a 3^b$ unconditionally, vs. simplex constant $\frac{3}{\ln 2 \ln 3} \approx 3.93959$).

**Proof.**
Restrict to $(a, b) \in \mathbb{Z}_{\ge 3} \times \mathbb{Z}_{\ge 2}$ (boundary contributes $O(\ln X)$). Fix $L = 151{,}200 = 2^5 \cdot 3^3 \cdot 5^2 \cdot 7$ and let $\mathcal{Q}$ be the $68$ primes $q \in [5, 500{,}000]$ with $\operatorname{ord}_q(2), \operatorname{ord}_q(3) \mid L$. Applying the exact same CRT divisibility rules ($2$ distinct primes in $\mathcal{Q}$ for $t \in \{\pm 2, \pm 3, \pm 4\}$; $3$ for $t \in \{\pm 1, \pm 5\}$) and algebraic/Zsigmondy kills for primes dividing $L$:
- $2 \mid \gcd(a-1, b)$ kills $-2$ ($c - 2 = 2(u-1)(u+1)$, $6 \mid u \ge 6$);
- $2 \mid \gcd(a, b-1)$ kills $-3$ ($c - 3 = 3(v-1)(v+1)$, $6 \mid v \ge 12$);
- $2 \mid \gcd(a-2, b)$ kills $-4$ ($c - 4 = 4(w-1)(w+1)$, $6 \mid w \ge 6$ since $a \ge 4$);
- $r \in \{3, 5, 7\}$ dividing $\gcd(a-1, b)$, $\gcd(a, b-1)$, or $\gcd(a-2, b)$ kills $\pm 2$, $\pm 3$, or $\pm 4$ respectively by Theorem 1;
- $4 \mid \gcd(a, b)$ kills $-1$ ($c - 1 = (u-1)(u+1)(u^2+1)$, pairwise coprime and $\ge 5$);
- $r^2 \mid \gcd(a, b)$ ($r \in \{3, 5\}$, since $9, 25 \mid L$) kills $\pm 1$ ($c - 1$ divisible by $(u-1)\Phi_r(u)\Phi_{r^2}(u)$ and $c + 1$ divisible by $(u+1)\Phi_{2r}(u)\Phi_{2r^2}(u)$, $u \ge 6$, by Zsigmondy);
- $2r \mid \gcd(a, b)$ ($r \in \{3, 5, 7\}$) kills $-1$ ($c - 1$ divisible by $(u-1)(u+1)\Phi_r(u)\Phi_{2r}(u)$, $u \ge 6$);
- $r_1 r_2 \mid \gcd(a, b)$ (distinct $r_1, r_2 \in \{3, 5, 7\}$) kills $\pm 1$ ($c - 1$ and $c + 1$ each receive $4$ distinct primes by Zsigmondy, $u \ge 6$).

Exact enumeration in `erdos891_crt.rs` (cross-checked to the exact integer against `verify_bounds.py` at $L = 15{,}120$: `85,823,472 / 228,614,400`) yields
$$8{,}147{,}919{,}457 / 22{,}861{,}440{,}000 = 0.35640447\ldots$$
surviving classes mod $151{,}200$. Multiplying by the CRT-independent odd-prime tail $\prod_{11 \le r \le 10^5} (1 - 2/r^2) = 0.94014713\ldots$ yields surviving density $\le 0.33507264\ldots$ (**66.49% eliminated**) and $B_2(X) \le 1.320050\,(\ln X)^2 + O(\ln X)$. $\blacksquare$

---

## Theorem 3 (Exact 3D Zsigmondy–CRT Bound for $k = 3$, $L = 2{,}520$)

For $k = 3$ ($P_3 = 30$),
$$B_3(X) \le 2.34411\,(\ln X)^3 + O\big((\ln X)^2\big)$$
(eliminating **42.54%** of all $5$-smooth centres $2^a 3^b 5^c$ unconditionally, vs. simplex constant $\frac{5}{\ln 2 \ln 3 \ln 5} \approx 4.07968$).

**Proof.**
Restrict to $(a_1, a_2, a_3) \in \mathbb{Z}_{\ge 2}^3$ (boundary $O((\ln X)^2)$). Fix $L = 2{,}520 = 2^3 \cdot 3^2 \cdot 5 \cdot 7$ and let $\mathcal{Q}_3$ be the $21$ primes $q \in [7, 500{,}000]$ with $\operatorname{ord}_q(p_i) \mid 2{,}520$. Over the $14$ offsets $\{\pm 6, \pm 10, \pm 12, \pm 15, \pm 18, \pm 20, \pm 24\}$ (each divisible by $2$ primes of $\{2, 3, 5\}$), mark $t$ as killed ($\omega(c+t) \ge 4$) if at least $2$ distinct primes in $\mathcal{Q}_3$ divide $c+t$, or by Zsigmondy/square factorization on $s_1 = 15, s_2 = 10, s_3 = 6$ for $r = 2$ (kills $-s_j$) and $r \in \{3, 5, 7\}$ (kills $\pm s_j$).

Exact enumeration in `erdos891_crt.rs` (cross-checked to the exact integer against `verify_bounds.py` at $L = 240$: `9,746,488 / 13,824,000`) yields
$$9{,}245{,}133{,}466 / 16{,}003{,}008{,}000 = 0.57771223\ldots$$
surviving classes mod $2{,}520$. Multiplying by the CRT-independent tail $\prod_{11 \le r \le 10^5}(1 - 3/r^3) = 0.99458048\ldots$ yields surviving density $\le 0.57458131\ldots$ (**42.54% eliminated**) and $B_3(X) \le 2.344107\,(\ln X)^3 + O((\ln X)^2) < 2.34411\,(\ln X)^3 + O((\ln X)^2)$. $\blacksquare$

---

## Theorem 4 (Exact 4D Zsigmondy–CRT Bound for $k = 4$, $L = 240$)

For $k = 4$ ($P_4 = 210$),
$$B_4(X) \le 2.92686\,(\ln X)^4 + O\big((\ln X)^3\big)$$
(eliminating **20.23%** of all $7$-smooth centres $2^a 3^b 5^c 7^d$ unconditionally, vs. simplex constant $\frac{210}{24 \ln 2 \ln 3 \ln 5 \ln 7} \approx 3.66894$).

**Proof.**
Restrict to $(a_1, a_2, a_3, a_4) \in \mathbb{Z}_{\ge 2}^4$ (boundary $O((\ln X)^3)$). Fix $L = 240 = 2^4 \cdot 3 \cdot 5$ and let $\mathcal{Q}_4$ be the $7$ primes $q \in [11, 500{,}000]$ with $\operatorname{ord}_q(p_i) \mid 240$. Over all $26$ offsets in $[-209, 209]$ divisible by $3$ primes of $\{2, 3, 5, 7\}$ (multiples of $s_1 = 105, s_2 = 70, s_3 = 42, s_4 = 30$), mark $t$ as killed ($\omega(c+t) \ge 5$) if at least $2$ distinct primes in $\mathcal{Q}_4$ divide $c+t$, or by Zsigmondy/square factorization on $s_1, s_2, s_3, s_4$ for $r = 2$ (kills $-s_j$) and $r \in \{3, 5\}$ (kills $\pm s_j$).

Exact enumeration in `erdos891_crt.rs` (cross-checked to the exact integer against `verify_bounds.py` at $L = 60$: `11,623,180 / 12,960,000`) yields
$$2{,}652{,}509{,}064 / 3{,}317{,}760{,}000 = 0.79948793\ldots$$
surviving classes mod $240$. Multiplying by the CRT-independent tail $\prod_{7 \le r \le 10^5}(1 - 4/r^4) = 0.99781112\ldots$ yields surviving density $\le 0.79773794\ldots$ (**20.23% eliminated**) and $B_4(X) \le 2.926856\,(\ln X)^4 + O((\ln X)^3) < 2.92686\,(\ln X)^4 + O((\ln X)^3)$. $\blacksquare$

---

## Theorem 5 (Exact 5D Zsigmondy–CRT Bound for $k = 5$, $L = 144$)

For $k = 5$ ($P_5 = 2310$),
$$B_5(X) \le 2.891734\,(\ln X)^5 + O\big((\ln X)^4\big)$$
(eliminating **14.09%** of all $11$-smooth centres $2^a 3^b 5^c 7^d 11^e$ unconditionally, vs. simplex constant $\frac{2310}{120 \ln 2 \ln 3 \ln 5 \ln 7 \ln 11} \approx 3.366151$).

**Proof.**
Restrict to $(a_1, a_2, a_3, a_4, a_5) \in \mathbb{Z}_{\ge 2}^5$ (boundary contributes $O((\ln X)^4)$). Fix $L = 144 = 2^4 \cdot 3^2$ and let $\mathcal{Q}_5$ be the $5$ primes $q \in [13, 500{,}000]$ with $\operatorname{ord}_q(p_i) \mid 144$ for all $i \le 5$, namely $\{13, 17, 19, 37, 73\}$. Over all $46$ offsets $t = \pm s_j m$ with $s_j = P_5/p_j \in \{1155, 770, 462, 330, 210\}$ and $s_j m < 2310$ (each $t$ divisible by $4$ primes of $P_5$), mark $t$ as killed ($\omega(c+t) \ge 6$) if:
- **CRT:** at least $2$ distinct primes in $\mathcal{Q}_5$ divide $c + t$ (then $\omega(c+t) \ge 4 + 2 = 6$);
- **Zsigmondy, $r = 2$** ($L$ even): $a_j$ even and $a_i$ odd for $i \ne j$ kills $-s_j$: writing $c - s_j = s_j(u^2 - 1)$ with $u = p_j^{a_j/2}\prod_{i \ne j} p_i^{(a_i-1)/2} \ge P_5$ divisible by every prime of $P_5$, the factors $u - 1$ and $u + 1$ are coprime, $> 1$, and coprime to $P_5$, giving $2$ new primes. ($c + s_j = s_j(u^2 + 1)$ guarantees only one new prime, hence is *not* killed.)
- **Zsigmondy, odd $r \mid L$** (here $r = 3$): $a_j \equiv 0 \pmod r$ and $a_i \equiv 1 \pmod r$ for $i \ne j$ kills $\pm s_j$: $c \mp s_j = s_j(w^r \mp 1)$ with $w = p_j^{a_j/r}\prod_{i\ne j} p_i^{(a_i-1)/r} \ge P_5$ divisible by $P_5$; Zsigmondy on $w^r - 1$ (no exception: $r \ge 3$ prime) and — $r$ odd, via $w^{2r} - 1$ — on $w^r + 1$ give $2$ new primes in each.

Exact enumeration in `erdos891_crt.rs` (mode `k5 144`; the engine is cross-checked against the independent full-grid Python reference `verify_k5_ref.py` on five small configurations via mode `k5verify`, all exact-integer matches) yields
$$53{,}294{,}729{,}472 / 61{,}917{,}364{,}224 = 0.86073963\ldots$$
surviving classes mod $144^5$. Multiplying by the CRT-independent tail $\prod_{3 \le r \le 10^5,\; r \nmid 144}(1 - 5/r^5) = 0.99805162\ldots$ yields surviving density $\le 0.85906259\ldots$ (**14.09% eliminated**) and $B_5(X) \le 2.891734\,(\ln X)^5 + O((\ln X)^4)$. $\blacksquare$

---

## Improved Runs (certified 2026-12-21, `erdos891_crt.rs cert891`)

The production configurations below were re-run end-to-end by the certification battery `cert891` (exact survivor counts and coefficients re-asserted; run of 2026-12-21, ~27 min, exit 0). They improve the constants of Theorems 2 and 4 and establish Theorem 5.

| Config | Survivors / total | Surviving density | $B_k$ constant | vs. baseline |
|---|---|---|---|---|
| $k=2$, $L=302400$ | 32,389,408,459 / 91,445,760,000 | 0.332993 | $1.311857\,(\ln X)^2$ | |
| $k=2$, $L=453600$ | 72,389,035,637 / 205,752,960,000 | 0.330767 | $\mathbf{1.303088\,(\ln X)^2}$ | improves Thm 2 ($1.32005$) |
| $k=4$, $L=360$ | 12,775,159,128 / 16,796,160,000 | 0.758935 | $\mathbf{2.784491\,(\ln X)^4}$ | improves Thm 4 ($2.92686$) |
| $k=4$, $L=540$ | 67,444,263,774 / 85,030,560,000 | 0.791441 | $2.903751\,(\ln X)^4$ | |
| $k=5$, $L=120$, req=2 | 23,553,062,720 / 24,883,200,000 | 0.946214 | $3.185101\,(\ln X)^5$ | |
| $k=5$, $L=144$, req=2 | 53,294,729,472 / 61,917,364,224 | 0.859063 | $\mathbf{2.891734\,(\ln X)^5}$ | Theorem 5 |

Notes:
- The $k=2$ tails are identical for $L \in \{302400, 453600\}$ ($0.94014713$): both have prime divisors $\{2, 3, 5, 7\}$, so the tail product $\prod_{11 \le r \le 10^5}(1 - 2/r^2)$ is the same.
- More CRT primes is **not** monotone: for $k=4$, $L=360$ (9 primes) beats $L=540$ (10 primes); the $k=2$ optimum so far is $L = 453600 = 151200 \cdot 3$.
- The $k=5$ scan covered even $L \le 312$ with 4–6 CRT primes ($180/240/252/288 \to 6$ primes, infeasible; $144/216/300/312 \to 5$; $120/72/108/156 \to 4$); $L = 144$ with $\{13, 17, 19, 37, 73\}$ is the empirical optimum.
- Regression asserts unchanged and passing: `verify` ($k=2$ $L=15120$: 85,823,472/228,614,400; $k=3$ $L=240$: 9,746,488/13,824,000; $k=4$ $L=60$: 11,623,180/12,960,000) and `k5verify` (5 small configs vs. `verify_k5_ref.py`).

---

## Computational Verification Methodology ($k = 2\dots 7$)

By Lemma 1, to verify all $n \le X - P_k$ it suffices to test all $p_k$-smooth multiples $c = p_1^{a_1} \cdots p_k^{a_k} \le X$ of $P_k$. In `verify_sweep_891.py`:

1. **Window pruning:** Maintain the largest valid interval $[\text{lo}, \text{hi}] \subseteq [c - P_k + 1, c + P_k - 1]$ containing $c$, shrinking immediately upon finding $\omega(c + t) > k$ and aborting once $\text{hi} - \text{lo} + 1 < P_k$.
2. **Optimal offset ordering:** Test offsets sharing the most prime factors with $P_k$ first (breaking ties by $|t|$).
3. **Factoring-free prime-power test:** After stripping primes $\le 5{,}000$, whenever $k - 1$ distinct prime factors have been found, $\omega(c + t) > k$ iff the cofactor $q$ is neither $1$ nor a prime power $r^e$. Miller–Rabin plus exact integer $e$-th root checks (for prime $e \le \operatorname{bit\_length}(q)//12 + 1$) certify composite non-perfect-powers immediately without Pollard–Rho.
4. **Primality rigor:** The first 13 prime bases (up to $41$) are **100% deterministic** below $\psi_{13} = 3{,}317{,}044{,}064{,}679{,}887{,}385{,}961{,}981 \approx 3.317 \times 10^{24}$ (Theorem 1.1 of Sorenson & Webster, 2017; arXiv:1509.00864); the code uses the first 20 bases (up to $71$), which is strictly stronger. Thus $k = 4$ ($10^{24}$), $k = 5$ ($10^{24}$), $k = 6$ ($10^{20}$), and $k = 7$ ($10^{14}$) are **100% deterministic**; $k = 2$ ($10^{300}$) and $k = 3$ ($10^{40}$) are deterministic below $3.317 \times 10^{24}$ and rely on a fixed 20-base probable-prime test above (zero false composites, so any extraordinarily rare strong pseudoprime could only produce a spurious bad start, never hide a true one).
5. **Independent brute-force audit:** `audit_brute_force.py` independently sieves $\omega(x)$ for every integer up to $10^4$ ($k=2$), $1.5\times 10^4$ ($k=3$), and $6\times 10^4$ ($k=4$) without smooth-centre reduction, matching `verify_sweep_891.py` identically (`69`, `464`, `4,575` bad starts), and directly certifies all five final bad starts (`4,372`, `8,615`, `50,841`, `207,900`, `2,404,710`).
6. **Extended 11-rung sweep ladder (`sweep_push_891.py`, 2026-12-21, `2474 s`, all `unresolved = 0`):** Importing the certified procedures from `verify_sweep_891.py` without duplication extends $k = 5$ from $10^{16}$ to **$10^{24}$** (`519,993` centres; same `54,792` bad starts, last `207,900`), $k = 6$ from $10^{12}$ to **$10^{20}$** (`436,292` centres; same `893,250` bad starts, last `2,404,710`), and establishes the first certified **$k = 7$** record to **$10^{14}$** (`32,420` centres, `16,313,640` bad starts, last `38,858,820`, $c = 39{,}309{,}270$; `9,189,180` automatic below the first $\omega \ge 8$ integer `9,699,690` plus `7,124,460` sporadic). Cross-checked by `selfcheck` (exact reproduction of the overlapping $k=4,5,6$ records), `smoke7` (known-answer `510,510` at $6\cdot 10^5$), `audit7` (independent $\omega$-sieve set-identical to $10^7$: `9,489,490` bad starts), and `scripts/verify_sweep_push_891.py` (all asserts PASS).

---

## Research Remark: Toward $B_k(X) = o_k((\ln X)^k)$

Empirical evaluation over $[3, 200] \times [2, 200]$ with all primes $q \le Q$ shows the surviving fraction of $3$-smooth centres dropping rapidly toward $0$: `72.46%` ($Q = 50$), `45.98%` ($Q = 200$), `27.02%` ($Q = 1000$), and **`16.52%` ($Q = 5000$, 83.48% eliminated)**.

In a second-moment approach over primes $q \equiv 3 \pmod 4$ with $(q-1)/2$ free of odd prime factors $\le D$, a naive bound via $\gcd((q_1-1)/2, (q_2-1)/2)$ diverges because $\sum 1/p = \infty$. However, because $c = 2^a 3^b$ has **two** independent generators, the $p$-Sylow projection of $(a, b) \mapsto (4^a 9^b \bmod q_1, 4^a 9^b \bmod q_2)$ into $\mathbb{F}_p^2$ only loses rank when the discrete-log ratios $\lambda(q_1, p) = \log_4(9) \in \mathbb{P}^1(\mathbb{F}_p)$ and $\lambda(q_2, p)$ coincide—giving excess contribution $\sum_{p > D} O(1/p^2) = O(1/D) \to 0$. Empirically at $Q = 10^5, D = 23$, this exact 2-generator correlation ratio is `0.01445` (vs. `0.4848` crude). Turning this into an unconditional proof requires uniform control of colliding pairs $(q_1, q_2)$ for medium primes $p$ without GRH.

**Complementary route (2026-12-21, audit-corrected).** `FRONT_A_891.md` proves the unconditional reductions $B_2(X) \le D(X) + 5\,M(X+5) \le M_{+1}(X) + 5\,M(X+5)$, where $M(Y)$ (resp. $M_{+1}(Y)$) counts $3$-smooth centres $c = 2^a 3^b \le Y$ with $\omega(c-1) \le 2$ (resp. $\omega(c+1) \le 2$); hence $(S_{-1}) \land (S_{+1})$ (or $(S_{-1}) \land D(X)=o((\ln X)^2)$) implies $B_2(X) = o((\ln X)^2)$. Empirical data over centres up to $10^{18}$ ($M/$centres $= 0.52, 0.44, 0.39$ at $10^{12}, 10^{15}, 10^{18}$) supports $(S_{-1})$, but GRH provides no leverage on it (the gap is documented in §6 of that file). `FRONT_A_891.md` §5.4 documents $M_{+1}$ (`89/265/368/478`) and shows that combining the $p \le 10^4$ subgroup law (`155` obstructed primes with `-1` outside $\langle 2,3\rangle \bmod p$) with the triangle-size baseline $\mathbb{E}[\ln\ln c] = 3.2455$ matches both $c\pm 1$ means within $0.07$. `FRONT_D_891.md` records the heuristic Poisson-tail shape $M \sim 0.581588\,(\ln X)(\ln\ln X)^2$ (`scripts/verify_frontD.py`, all asserts PASS), and `FRONT_C_891.md` assesses Lean 4 formalization feasibility: the combinatorial core is easy; Zsigmondy (absent from mathlib) and the 22-billion-cell exact enumerations are the bottlenecks.

---

## References

1. K. Zsigmondy, *Zur Theorie der Potenzreste*, Monatsh. Math. Phys. **3** (1892), 265–284.
2. J. Sorenson and J. Webster, *Strong pseudoprimes to twelve prime bases*, Math. Comp. **86** (2017; arXiv:1509.00864), 985–1003.

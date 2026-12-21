# Smooth-Centre Reduction, Zsigmondy–CRT Density Bounds, and Certified Sweeps for Erdős Problem #891

## Problem Statement

Let $2 = p_1 < p_2 < \cdots$ be the sequence of prime numbers. For an integer $k \ge 2$, set
$$P_k = p_1 p_2 \cdots p_k.$$
For a positive integer $m$, let $\omega(m)$ denote the number of **distinct** prime factors of $m$. Call an integer $n \ge 1$ a **bad start** (for $k$) if
$$\omega(x) \le k \qquad \text{for every } x \in [n, n + P_k),$$
and let $B_k(X) = \#\{1 \le n \le X : n \text{ is a bad start for } k\}$.

Erdős Problem #891 asks whether $B_k(X) = O_k(1)$ for every $k \ge 2$. The full conjecture remains **open**. This document proves unconditional upper bounds on $B_k(X)$ for **every** $k \ge 2$, explicit multi-dimensional Zsigmondy–CRT bounds for $k = 2, 3, 4$, and describes certified multi-core sweeps for $k = 2, 3, 4, 5, 6$.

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

## Theorem 2 (Exact Zsigmondy–CRT Bound for $k = 2$, $L = 15{,}120$)

For $k = 2$ ($P_2 = 6$),
$$B_2(X) \le 1.39044\,(\ln X)^2 + O(\ln X)$$
(eliminating **64.71%** of all $3$-smooth centres $2^a 3^b$ unconditionally, vs. simplex constant $\frac{3}{\ln 2 \ln 3} \approx 3.93959$).

**Proof.**
Restrict to $(a, b) \in \mathbb{Z}_{\ge 3} \times \mathbb{Z}_{\ge 2}$ (boundary contributes $O(\ln X)$). Fix $L = 15{,}120 = 2^4 \cdot 3^3 \cdot 5 \cdot 7$ and let $\mathcal{Q}$ be the $41$ primes $q \in [5, 200{,}000]$ with $\operatorname{ord}_q(2), \operatorname{ord}_q(3) \mid L$. For each $(a, b) \in (\mathbb{Z}/L\mathbb{Z})^2$ and $t \in \{-5, \dots, -1, 1, \dots, 5\}$, we mark $t$ as **killed** ($\omega(c + t) \ge 3$) whenever:

1. **CRT divisibility:** at least $2$ distinct primes in $\mathcal{Q}$ divide $c + t$ for $t \in \{\pm 2, \pm 3, \pm 4\}$ (combined with $2 \mid c+t$ or $3 \mid c+t$), or at least $3$ distinct primes in $\mathcal{Q}$ divide $c + t$ for $t \in \{\pm 1, \pm 5\}$.
2. **Algebraic / Zsigmondy kills (for primes dividing $L = 2^4 \cdot 3^3 \cdot 5 \cdot 7$):**
   - $2 \mid \gcd(a-1, b)$ kills $-2$ ($c - 2 = 2(u-1)(u+1)$, $6 \mid u \ge 6$);
   - $2 \mid \gcd(a, b-1)$ kills $-3$ ($c - 3 = 3(v-1)(v+1)$, $6 \mid v \ge 12$);
   - $2 \mid \gcd(a-2, b)$ kills $-4$ ($c - 4 = 4(w-1)(w+1)$, $6 \mid w \ge 6$ since $a \ge 4$);
   - $r \in \{3, 5, 7\}$ dividing $\gcd(a-1, b)$, $\gcd(a, b-1)$, or $\gcd(a-2, b)$ kills $\pm 2$, $\pm 3$, or $\pm 4$ respectively by Theorem 1;
   - $4 \mid \gcd(a, b)$ kills $-1$ ($c - 1 = (u-1)(u+1)(u^2+1)$, pairwise coprime and $\ge 5$);
   - $9 \mid \gcd(a, b)$ kills $\pm 1$ ($c - 1 = (u-1)\Phi_3(u)\Phi_9(u)$ and $c + 1$ divisible by $(u+1)\Phi_6(u)\Phi_{18}(u)$, $u \ge 6$, by Zsigmondy);
   - $2r \mid \gcd(a, b)$ ($r \in \{3, 5, 7\}$) kills $-1$ ($c - 1$ divisible by $(u-1)(u+1)\Phi_r(u)\Phi_{2r}(u)$, $u \ge 6$);
   - $r_1 r_2 \mid \gcd(a, b)$ (distinct $r_1, r_2 \in \{3, 5, 7\}$) kills $\pm 1$ ($c - 1$ and $c + 1$ each receive $4$ distinct primes by Zsigmondy, $u \ge 6$).

Exact enumeration in `verify_bounds.py` yields $85{,}823{,}472 / 228{,}614{,}400 = 0.37540711\ldots$ surviving classes mod $15{,}120$. Multiplying by the CRT-independent odd-prime tail $\prod_{11 \le r \le 10^5} (1 - 2/r^2) = 0.94014713\ldots$ yields surviving density $\le 0.35293792\ldots$ (**64.71% eliminated**) and $B_2(X) \le 1.390432\,(\ln X)^2 + O(\ln X) < 1.39044\,(\ln X)^2 + O(\ln X)$. $\blacksquare$

---

## Theorem 3 (Exact 3D Zsigmondy–CRT Bound for $k = 3$, $L = 240$)

For $k = 3$ ($P_3 = 30$),
$$B_3(X) \le 2.83574\,(\ln X)^3 + O\big((\ln X)^2\big)$$
(eliminating **30.49%** of all $5$-smooth centres $2^a 3^b 5^c$ unconditionally, vs. simplex constant $\frac{5}{\ln 2 \ln 3 \ln 5} \approx 4.07968$).

**Proof.**
Restrict to $(a_1, a_2, a_3) \in \mathbb{Z}_{\ge 2}^3$ (boundary $O((\ln X)^2)$). Fix $L = 240 = 2^4 \cdot 3 \cdot 5$ and $\mathcal{Q}_3 = \{7, 11, 13, 17, 31, 41, 61, 241\}$ (all primes $q \in [7, 200{,}000]$ with $\operatorname{ord}_q(p_i) \mid 240$). Over the $14$ offsets $\{\pm 6, \pm 10, \pm 12, \pm 15, \pm 18, \pm 20, \pm 24\}$ (each divisible by $2$ primes of $\{2, 3, 5\}$), mark $t$ as killed ($\omega(c+t) \ge 4$) if at least $2$ distinct primes in $\mathcal{Q}_3$ divide $c+t$, or by Zsigmondy/square factorization on $s_1 = 15, s_2 = 10, s_3 = 6$ for $r = 2$ (kills $-s_j$) and $r \in \{3, 5\}$ (kills $\pm s_j$).

Exact enumeration in `verify_bounds.py` yields $9{,}746{,}488 / 13{,}824{,}000 = 0.70504109\ldots$ surviving classes mod $240$. Multiplying by the CRT-independent tail $\prod_{7 \le r \le 10^5}(1 - 3/r^3) = 0.98588153\ldots$ yields surviving density $\le 0.69508698\ldots$ (**30.49% eliminated**) and $B_3(X) \le 2.835731\,(\ln X)^3 + O((\ln X)^2) < 2.83574\,(\ln X)^3 + O((\ln X)^2)$. $\blacksquare$

---

## Theorem 4 (Exact 4D Zsigmondy–CRT Bound for $k = 4$, $L = 60$)

For $k = 4$ ($P_4 = 210$),
$$B_4(X) \le 3.28330\,(\ln X)^4 + O\big((\ln X)^3\big)$$
(eliminating **10.51%** of all $7$-smooth centres $2^a 3^b 5^c 7^d$ unconditionally, vs. simplex constant $\frac{210}{24 \ln 2 \ln 3 \ln 5 \ln 7} \approx 3.66894$).

**Proof.**
Restrict to $(a_1, a_2, a_3, a_4) \in \mathbb{Z}_{\ge 2}^4$ (boundary $O((\ln X)^3)$). Fix $L = 60 = 2^2 \cdot 3 \cdot 5$ and $\mathcal{Q}_4 = \{11, 13, 31, 61\}$ (all primes $q \in [11, 200{,}000]$ with $\operatorname{ord}_q(p_i) \mid 60$). Over all $26$ offsets in $[-(209), 209]$ divisible by $3$ primes of $\{2, 3, 5, 7\}$ (multiples of $s_1 = 105, s_2 = 70, s_3 = 42, s_4 = 30$), mark $t$ as killed ($\omega(c+t) \ge 5$) if at least $2$ distinct primes in $\mathcal{Q}_4$ divide $c+t$, or by Zsigmondy/square factorization on $s_1, s_2, s_3, s_4$ for $r = 2$ (kills $-s_j$) and $r \in \{3, 5\}$ (kills $\pm s_j$).

Exact enumeration in `verify_bounds.py` yields $11{,}623{,}180 / 12{,}960{,}000 = 0.89685031\ldots$ surviving classes mod $60$. Multiplying by the CRT-independent tail $\prod_{7 \le r \le 10^5}(1 - 4/r^4) = 0.99781112\ldots$ yields surviving density $\le 0.89488721\ldots$ (**10.51% eliminated**) and $B_4(X) \le 3.283291\,(\ln X)^4 + O((\ln X)^3) < 3.28330\,(\ln X)^4 + O((\ln X)^3)$. $\blacksquare$

---

## Computational Verification Methodology ($k = 2\dots 6$)

By Lemma 1, to verify all $n \le X - P_k$ it suffices to test all $p_k$-smooth multiples $c = p_1^{a_1} \cdots p_k^{a_k} \le X$ of $P_k$. In `verify_sweep_891.py`:

1. **Window pruning:** Maintain the largest valid interval $[\text{lo}, \text{hi}] \subseteq [c - P_k + 1, c + P_k - 1]$ containing $c$, shrinking immediately upon finding $\omega(c + t) > k$ and aborting once $\text{hi} - \text{lo} + 1 < P_k$.
2. **Optimal offset ordering:** Test offsets sharing the most prime factors with $P_k$ first (breaking ties by $|t|$).
3. **Factoring-free prime-power test:** After stripping primes $\le 5{,}000$, whenever $k - 1$ distinct prime factors have been found, $\omega(c + t) > k$ iff the cofactor $q$ is neither $1$ nor a prime power $r^e$. Miller–Rabin plus exact integer $e$-th root checks (for prime $e \le \operatorname{bit\_length}(q)//12 + 1$) certify composite non-perfect-powers immediately without Pollard–Rho.
4. **Primality rigor:** Testing the first 20 prime bases (up to $71$) is **100% deterministic** below $3{,}317{,}044{,}064{,}679{,}887{,}385{,}961{,}981 \approx 3.317 \times 10^{24}$ (Sorenson & Webster, 2017; arXiv:1509.00864). Thus $k = 4$ ($10^{24}$), $k = 5$ ($10^{16}$), and $k = 6$ ($10^{12}$) are **100% deterministic**; $k = 2$ ($10^{300}$) and $k = 3$ ($10^{40}$) are deterministic below $3.317 \times 10^{24}$ and rely on a fixed 20-base probable-prime test above (zero false composites, so any extraordinarily rare strong pseudoprime could only produce a spurious bad start, never hide a true one).
5. **Independent brute-force audit:** `audit_brute_force.py` independently sieves $\omega(x)$ for every integer up to $10^4$ ($k=2$), $1.5\times 10^4$ ($k=3$), and $6\times 10^4$ ($k=4$) without smooth-centre reduction, matching `verify_sweep_891.py` identically (`69`, `464`, `4,575` bad starts), and directly certifies all five final bad starts (`4,372`, `8,615`, `50,841`, `207,900`, `2,404,710`).

---

## Research Remark: Toward $B_k(X) = o_k((\ln X)^k)$

Empirical evaluation over $[3, 200] \times [2, 200]$ with all primes $q \le Q$ shows the surviving fraction of $3$-smooth centres dropping rapidly toward $0$: `72.46%` ($Q = 50$), `45.98%` ($Q = 200$), `27.02%` ($Q = 1000$), and **`16.52%` ($Q = 5000$, 83.48% eliminated)**.

In a second-moment approach over primes $q \equiv 3 \pmod 4$ with $(q-1)/2$ free of odd prime factors $\le D$, a naive bound via $\gcd((q_1-1)/2, (q_2-1)/2)$ diverges because $\sum 1/p = \infty$. However, because $c = 2^a 3^b$ has **two** independent generators, the $p$-Sylow projection of $(a, b) \mapsto (4^a 9^b \bmod q_1, 4^a 9^b \bmod q_2)$ into $\mathbb{F}_p^2$ only loses rank when the discrete-log ratios $\lambda(q_1, p) = \log_4(9) \in \mathbb{P}^1(\mathbb{F}_p)$ and $\lambda(q_2, p)$ coincide—giving excess contribution $\sum_{p > D} O(1/p^2) = O(1/D) \to 0$. Empirically at $Q = 10^5, D = 23$, this exact 2-generator correlation ratio is `0.01445` (vs. `0.4848` crude). Turning this into an unconditional proof requires uniform control of colliding pairs $(q_1, q_2)$ for medium primes $p$ without GRH.

---

## References

1. K. Zsigmondy, *Zur Theorie der Potenzreste*, Monatsh. Math. Phys. **3** (1892), 265–284.
2. J. Sorenson and J. Webster, *Strong pseudoprimes to twelve prime bases*, Math. Comp. **86** (2017; arXiv:1509.00864), 985–1003.

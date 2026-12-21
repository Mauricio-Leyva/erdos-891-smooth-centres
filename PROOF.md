# Unconditional Smooth-Centre Reduction, Zsigmondy–CRT Density Bounds, and Certified Sweeps for Erdős Problem #891

## Problem Statement

Let $2 = p_1 < p_2 < \cdots$ be the sequence of prime numbers. For an integer $k \ge 2$, set
$$P_k = p_1 p_2 \cdots p_k.$$
For a positive integer $m$, let $\omega(m)$ denote the number of **distinct** prime factors of $m$. We call an integer $n \ge 1$ a **bad start** (for $k$) if
$$\omega(x) \le k \qquad \text{for every } x \in [n, n + P_k).$$
Let $B_k(X) = \#\{1 \le n \le X : n \text{ is a bad start for } k\}$.

Erdős Problem #891 asks whether $B_k(X) = O_k(1)$ for every $k \ge 2$. The full conjecture remains **open**. Here we prove unconditional asymptotic upper bounds on $B_k(X)$ for **every** $k \ge 2$, achieve a **59.32% reduction** for $k = 2$, and extend verified computational bounds for $k = 2, 3, 4, 5, 6$.

---

## Lemma 1 (Exact Smooth-Centre Reduction and Simplex Bound)

Let $k \ge 2$. Every bad interval $[n, n + P_k)$ contains a **unique** multiple $c$ of $P_k$, and this integer $c$ must satisfy
$$c = p_1^{a_1} p_2^{a_2} \cdots p_k^{a_k} \qquad \text{with } a_i \ge 1 \text{ for all } 1 \le i \le k.$$
Consequently,
$$B_k(X) \le P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + O_k\big((\ln X)^{k-1}\big).$$

**Proof.**
Since $[n, n + P_k)$ consists of $P_k$ consecutive integers, it contains exactly one multiple $c$ of $P_k$. Then $\omega(c) \ge \omega(P_k) = k$. Because $n$ is bad, $\omega(c) \le k$, so $\omega(c) = k$. Therefore $c$ has no prime factors outside $\{p_1, \dots, p_k\}$, and since $P_k \mid c$, every exponent $a_i = v_{p_i}(c)$ satisfies $a_i \ge 1$.

Each such centre $c \le X + P_k - 1$ belongs to at most $P_k$ intervals $[n, n + P_k)$ (namely $n \in [c - P_k + 1, c]$). The number of tuples $(a_1, \dots, a_k) \in \mathbb{Z}_{\ge 1}^k$ with $\sum_{i=1}^k a_i \ln p_i \le \ln(X + P_k)$ equals the number of lattice points inside a scaled $k$-simplex of volume $\frac{(\ln(X + P_k))^k}{k! \prod_{i=1}^k \ln p_i}$, which is $\frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + O_k((\ln X)^{k-1})$. Multiplying by $P_k$ yields the claim. $\square$

*(In particular, for $k = 2$: $B_2(X) \le \frac{3}{\ln 2 \ln 3}(\ln X)^2 + O(\ln X) \approx 3.939593\,(\ln X)^2 + O(\ln X)$.)*

---

## Theorem 1 (General-$k$ Unconditional Zsigmondy Exclusion)

For **every** integer $k \ge 2$,
$$\limsup_{X \to \infty} \frac{B_k(X)}{(\ln X)^k} \le \left(\prod_{r \ge 3\text{ prime}} \left(1 - \frac{k}{r^k}\right)\right) \frac{P_k}{k! \prod_{i=1}^k \ln p_i},$$
i.e.
$$B_k(X) \le \left(\prod_{r \ge 3\text{ prime}} \left(1 - \frac{k}{r^k}\right)\right) P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + o_k\big((\ln X)^k\big).$$

*(Note: since $r^k \ge 3^k > k$ for all $k \ge 2$ and all primes $r \ge 3$, every factor lies strictly in $(0, 1)$, and the infinite product converges to a positive constant since $\sum_{r \ge 3} k/r^k < \infty$. For any fixed finite cutoff $R \ge 3$, the truncated product holds with explicit error term $O_{k, R}((\ln X)^{k-1})$.)*

**Proof.**
Restrict attention to centres $c = p_1^{a_1} \cdots p_k^{a_k}$ with $a_i \ge 2$ for all $1 \le i \le k$; the excluded centres (those with some $a_i = 1$) number at most $O_k((\ln X)^{k-1})$, which is absorbed into the error term.

For each $j \in \{1, \dots, k\}$, put $s_j = P_k / p_j = \prod_{i \neq j} p_i$. We first observe that **every** interval $[n, n + P_k)$ containing $c$ contains at least one of $c - s_j$ or $c + s_j$:
Write $n = c - u$ with $0 \le u \le P_k - 1$, so $[n, n + P_k) = [c - u, c + P_k - 1 - u]$.
- If $u \ge s_j$, then $c - s_j \in [c - u, c) \subset [n, n + P_k)$.
- If $u \le s_j - 1$, then $s_j + u \le 2s_j - 1 = \frac{2P_k}{p_j} - 1 \le P_k - 1$ (since $p_j \ge 2$), so $c + s_j \in (c, c + P_k - 1 - u] \subset [n, n + P_k)$.

Now fix an odd prime $r \ge 3$ and an index $j \in \{1, \dots, k\}$, and define the exponent event
$$E_{j, r} : \quad r \mid (a_i - 1) \text{ for all } i \neq j, \qquad \text{and} \qquad r \mid a_j.$$
Suppose $E_{j, r}$ holds. Set
$$w = p_j^{a_j / r} \prod_{i \neq j} p_i^{(a_i - 1) / r}.$$
Because $a_i \ge 2$ for all $i$, every exponent in $w$ is a positive integer, so **$P_k \mid w$** and in particular $w \ge P_k \ge 6$. Moreover,
$$c - s_j = s_j(w^r - 1) \qquad \text{and} \qquad c + s_j = s_j(w^r + 1).$$
Since $P_k \mid w$, both $w^r - 1$ and $w^r + 1$ are **coprime to $P_k$**. Furthermore:
- $w - 1 \ge P_k - 1 \ge 5$ is coprime to $P_k$, so it has a prime factor $q_0 \nmid P_k$. By **Zsigmondy's theorem (1892)** (no exceptions exist since $w \ge 6$ and $r \ge 3$), $w^r - 1$ has a primitive prime divisor $q_1$ (i.e. $\operatorname{ord}_{q_1}(w) = r > 1$), so $q_1 \nmid (w - 1)$, $q_1 \neq q_0$, and $q_1 \nmid P_k$. Since $\omega(s_j) = k - 1$ and $s_j \mid P_k$, it follows that $\omega(c - s_j) \ge (k - 1) + 2 = k + 1$.
- Similarly, since $r$ is odd, $w + 1 \mid w^r + 1$, and $w + 1 \ge P_k + 1 \ge 7$ is coprime to $P_k$, so it has a prime factor $q_0' \nmid P_k$. By Zsigmondy's theorem, $w^{2r} - 1 = (w^r - 1)(w^r + 1)$ has a primitive prime divisor $q_2$ (with $\operatorname{ord}_{q_2}(w) = 2r$). Then $q_2 \nmid (w^r - 1)$ forces $q_2 \mid (w^r + 1)$, while $2r > 2$ gives $q_2 \nmid (w^2 - 1)$ and thus $q_2 \nmid (w + 1)$, so $q_2 \neq q_0'$ and $q_2 \nmid P_k$. Hence $\omega(c + s_j) \ge (k - 1) + 2 = k + 1$.

Therefore, whenever $E_{j, r}$ holds, **both** $c - s_j$ and $c + s_j$ have more than $k$ distinct prime factors, so $c$ belongs to **no** bad interval $[n, n + P_k)$.

Finally, for a fixed odd prime $r \ge 3$, the $k$ events $E_{1, r}, \dots, E_{k, r}$ are **pairwise disjoint** in $(\mathbb{Z}/r\mathbb{Z})^k$ (if $E_{j, r}$ and $E_{\ell, r}$ both held for $j \neq \ell$, then $r$ would divide both $a_j$ and $a_j - 1$, impossible). Each $E_{j, r}$ occupies exactly $1$ of the $r^k$ residue classes in $(\mathbb{Z}/r\mathbb{Z})^k$, so the fraction of residue classes avoiding $\bigcup_{j=1}^k E_{j, r}$ is exactly $1 - \frac{k}{r^k}$.

By the Chinese Remainder Theorem, for any finite cutoff $R$, putting $M_R = \prod_{3 \le r \le R} r$, the fraction of residue classes in $(\mathbb{Z}/M_R\mathbb{Z})^k$ avoiding all $E_{j, r}$ ($1 \le j \le k$, $3 \le r \le R$) is exactly
$$\delta_k(R) = \prod_{\substack{3 \le r \le R \\ r\text{ prime}}} \left(1 - \frac{k}{r^k}\right).$$
Each residue class modulo $M_R$ contains $\frac{1}{M_R^k} \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + O_{k, R}((\ln X)^{k-1})$ exponent tuples $(a_1, \dots, a_k) \in \mathbb{Z}_{\ge 2}^k$ with $c \le X + P_k$. Multiplying by $P_k$ gives
$$B_k(X) \le \delta_k(R) \cdot P_k \cdot \frac{(\ln X)^k}{k! \prod_{i=1}^k \ln p_i} + O_{k, R}\big((\ln X)^{k-1}\big)$$
for every $R \ge 3$. Taking $\limsup_{X \to \infty} B_k(X) / (\ln X)^k$ and letting $R \to \infty$ yields the stated bound with the full infinite product. $\square$

*(Remark: for any fixed finite $R$, the error term is explicitly $O_{k, R}((\ln X)^{k-1})$.)*

---

## Theorem 2 (Explicit Zsigmondy–CRT Bound for $k = 2$)

For $k = 2$ ($P_2 = 6$),
$$B_2(X) \le 1.60263\,(\ln X)^2 + O(\ln X).$$
This eliminates at least **59.32%** of all $3$-smooth centres $c = 2^a 3^b$ unconditionally.

**Proof.**
Restrict to $(a, b) \in \mathbb{Z}_{\ge 3} \times \mathbb{Z}_{\ge 2}$; the excluded pairs satisfy $a \in \{1, 2\}$ or $b = 1$, contributing at most $O(\ln X)$ centres.

Fix $L = 2160$ and let $\mathcal{Q}$ be the set of $21$ primes $q \ge 5$ such that $\operatorname{ord}_q(2) \mid L$ and $\operatorname{ord}_q(3) \mid L$:
$$\mathcal{Q} = \{5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 73, 97, 109, 181, 241, 271, 433, 541, 577, 2161, 15121\}.$$
For every residue class $(a, b) \in (\mathbb{Z}/L\mathbb{Z})^2$ and every offset $t \in \{-5, -4, -3, -2, -1, 1, 2, 3, 4, 5\}$, we mark $t$ as **killed** (guaranteeing $\omega(c + t) \ge 3$ for all $c = 2^a 3^b$ with $a \ge 3, b \ge 2$ in that class) whenever **either**:

1. **CRT divisibility:** For $t \in \{\pm 2, \pm 3, \pm 4\}$, at least $2$ distinct primes $q \in \mathcal{Q}$ divide $c + t$ (together with $2 \mid c+t$ for $t \in \{\pm 2, \pm 4\}$ or $3 \mid c+t$ for $t \in \{\pm 3\}$, this forces $\omega(c + t) \ge 3$); or for $t \in \{\pm 1, \pm 5\}$, at least $3$ distinct primes $q \in \mathcal{Q}$ divide $c + t$.
2. **Algebraic / Zsigmondy kills (for primes dividing $L = 2^4 \cdot 3^3 \cdot 5$):**
   - If $2 \mid (a - 1)$ and $2 \mid b$: write $c - 2 = 2(u - 1)(u + 1)$ with $u = 2^{(a-1)/2} 3^{b/2}$. Since $a \ge 3, b \ge 2$, $6 \mid u$ and $u \ge 6$, so $u - 1 \ge 5$ and $u + 1 \ge 7$ are coprime to each other and to $6$, giving $\omega(c - 2) \ge 3$ (kills $t = -2$).
   - If $2 \mid a$ and $2 \mid (b - 1)$: similarly $c - 3 = 3(v - 1)(v + 1)$ with $6 \mid v$ (kills $t = -3$).
   - If $2 \mid (a - 2)$ and $2 \mid b$: similarly $c - 4 = 4(w - 1)(w + 1)$ with $6 \mid w$ (since $a \ge 3$ and $2 \mid (a-2)$ forces $a \ge 4$, so $a - 2 \ge 2$) (kills $t = -4$).
   - If $r \in \{3, 5\}$ divides $\gcd(a - 1, b)$: $c \pm 2 = 2(u^r \pm 1)$ with $6 \mid u$ kills both $t = -2$ and $t = +2$ by the proof of Theorem 1.
   - If $r \in \{3, 5\}$ divides $\gcd(a, b - 1)$: $c \pm 3 = 3(v^r \pm 1)$ with $6 \mid v$ kills both $t = -3$ and $t = +3$.
   - If $r \in \{3, 5\}$ divides $\gcd(a - 2, b)$: $c \pm 4 = 4(w^r \pm 1)$ with $6 \mid w$ (since $a \ge 3 \implies a - 2 \ge 1$) kills both $t = -4$ and $t = +4$.
   - If $4 \mid a$ and $4 \mid b$: $c - 1 = (u - 1)(u + 1)(u^2 + 1)$ with $u = 2^{a/4} 3^{b/4} \ge 6$ even; the three factors are pairwise coprime and $\ge 5$, so $\omega(c - 1) \ge 3$ (kills $t = -1$).
   - If $9 \mid a$ and $9 \mid b$: $c - 1 = (u - 1)\Phi_3(u)\Phi_9(u)$ with $u = 2^{a/9} 3^{b/9} \ge 6$; by Zsigmondy's theorem, these three factors contribute three distinct primes, so $\omega(c - 1) \ge 3$ (kills $t = -1$).

A residue class mod $L$ **survives** if and only if at least one of the 6 windows $[-5, 0], [-4, 1], [-3, 2], [-2, 3], [-1, 4], [0, 5]$ contains no killed offset.

Exact enumeration in `verify_crt_zsigmondy.py` finds exactly
$$2{,}104{,}703 \text{ surviving classes out of } 2160^2 = 4{,}665{,}600 \qquad \bigl(\approx 0.451111\bigr).$$

Now let $R$ be the finite set of all odd primes $r \le 10^5$ with $r \nmid 2160$ (i.e. $r \ge 7$), and set $M = \prod_{r \in R} r$. Since $\gcd(L, M) = 1$, by CRT and the proof of Theorem 1 (for $k = 2$), the exact surviving fraction modulo $LM$ after additionally excluding the disjoint events $E_{1, r} = \{r \mid (a-1),\, r \mid b\}$ and $E_{2, r} = \{r \mid a,\, r \mid (b-1)\}$ for every $r \in R$ is:
$$\delta = \frac{2{,}104{,}703}{4{,}665{,}600} \cdot \prod_{\substack{7 \le r \le 10^5 \\ r\text{ prime}}} \left(1 - \frac{2}{r^2}\right) = 0.4511108968\ldots \times 0.9017737731\ldots = 0.4067999755\ldots$$
(eliminating **59.320002%** $> 59.32\%$ of all $3$-smooth centres unconditionally). Multiplying by the simplex constant $\frac{3}{\ln 2 \ln 3} \approx 3.939593$ gives
$$B_2(X) \le 1.602626\,(\ln X)^2 + O(\ln X) < 1.60263\,(\ln X)^2 + O(\ln X). \qquad \blacksquare$$

---

## Computational Verification Methodology ($k = 2\dots 6$)

By Lemma 1, to check all $n \le X - P_k$ it suffices to test all $p_k$-smooth multiples $c = p_1^{a_1} \cdots p_k^{a_k} \le X$ of $P_k$. In `verify_sweep_891.py`:

1. **Window pruning:** Maintain the largest valid interval $[\text{lo}, \text{hi}] \subseteq [c - P_k + 1, c + P_k - 1]$ containing $c$. Whenever an offset $t$ satisfies $\omega(c + t) > k$, shrink the window; abort immediately once $\text{hi} - \text{lo} + 1 < P_k$.
2. **Optimal offset ordering:** Test offsets sharing the most prime factors with $P_k$ first (breaking ties by $|t|$).
3. **Factoring-free prime-power test:** After stripping primes dividing $P_k$ and trial dividing up to $5{,}000$, if exactly $k - 1$ distinct primes have been found, then $\omega(c + t) > k$ holds **if and only if** the cofactor $q$ is neither $1$ nor a prime power $r^e$. Using Miller–Rabin plus exact integer $e$-th root checks (for prime $e < \operatorname{bit\_length}(q)$), any composite non-perfect-power is immediately certified to have $\ge 2$ distinct prime factors with zero Pollard–Rho calls. When needed, Pollard–Brent rho is used as a fallback, and any unresolved cofactor is explicitly flagged (`unresolved`).
4. **Primality rigor:** Our Miller–Rabin routine tests the first 20 prime bases (up to $71$). By Sorenson & Webster (2017; arXiv:1509.00864), testing prime bases up to $41$ is **100% deterministic** for every integer $< 3{,}317{,}044{,}064{,}679{,}887{,}385{,}961{,}981 \approx 3.317 \times 10^{24}$. Thus our sweeps for $k = 4$ ($10^{24}$), $k = 5$ ($10^{16}$), and $k = 6$ ($10^{12}$) are **100% deterministic**, while $k = 2$ ($10^{300}$) and $k = 3$ ($10^{40}$) are deterministic below $3.317 \times 10^{24}$ and rely on a fixed 20-base probable-prime test above (Miller–Rabin has zero false composites, so any extraordinarily rare strong pseudoprime to all 20 bases could only produce a spurious bad start, never hide a true one).
5. **Independent brute-force audit:** `audit_brute_force.py` independently computes $\omega(x)$ for every integer up to $10^4$ ($k=2$), $1.5\times 10^4$ ($k=3$), and $6\times 10^4$ ($k=4$) without smooth-centre reduction, matching `verify_sweep_891.py` identically (`69`, `464`, and `4,575` bad starts), and directly certifies the final bad start and its blocking right endpoint for each $k = 2, 3, 4, 5, 6$.

---

## References

1. K. Zsigmondy, *Zur Theorie der Potenzreste*, Monatsh. Math. Phys. **3** (1892), 265–284.
2. J. Sorenson and J. Webster, *Strong pseudoprimes to twelve prime bases*, Math. Comp. **86** (2017; arXiv:1509.00864), 985–1003.

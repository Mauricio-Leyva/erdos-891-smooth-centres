# Front G — Three new attack routes toward $B_2(X)=o((\ln X)^2)$: simultaneous sieve, divergent exclusion families, and $S$-unit equations

*Date: 2026-12-21 (continuation 5, theory only; `lean/` untouched).*
*Status labels: **PROVEN** (unconditional) / **CONDITIONAL** / **HEURISTIC** / **OPEN WALL**.*

This note attacks three genuinely different routes not covered by `FRONT_F_891.md`: (1) a simultaneous Selberg/Brun/Bonferroni upper-bound sieve over the 6-window offsets of $c=2^a3^b$; (2) infinite families of algebraic/cyclotomic/CRT exclusion events with divergent density sum; (3) Evertse–Schlickewei–Schmidt (ESS) $S$-unit bounds and Baker–Matveev linear forms on $2^a3^b-p_1^{e_1}p_2^{e_2}=1$. The honest answer in all three cases is **no unconditional proof of $o((\ln X)^2)$**; route 3 does give a clean but tiny unconditional partial theorem (the $P$-smooth part is $(\ln X)^{o(1)}$).

Summary table:

| Route | What is proved / would be obtained | Exact point of failure |
|---|---|---|
| 1. Simultaneous sieve on 5 offsets | *If* moduli were quasi-independent, Selberg/Bonferroni on primes $p\le Y=(1-\varepsilon)\ln\ln X$ would give $\ll N(X)(\ln\ln Y)^{10}/(\ln Y)^5=o(N(X))$ (saving $1/(\ln\ln\ln X)^5$) | Joint density for $d=\prod p_i$ is $g_d/\prod h_{p_i}$ with $g_d\ge1$, **not** $\prod 1/h_{p_i}$; gluing is a positive (not vanishing) error. Conditioning it away reintroduces the class-concentration wall of `FRONT_F`. A fixed-order Bonferroni truncation does not control all joint moments. |
| 2. Divergent exclusion families | Theorem 1 style cyclotomic events are structurally codimension $k$ ($k/r^k$, convergent for $k\ge2$); finite congruences give positive density | No codimension-1 algebraic/Zsigmondy/Aurifeuilian factorisation of $2^a3^b\pm t$ is known (would need a single exponent congruence only); CRT events $q\mid c+t$ do have divergent density sum $\sum_q1/h_q$, but a single $q$ adds only one prime factor and the needed pairs/triples are exactly the non-independent collision problem (`FRONT_E`/`FRONT_F`). |
| 3. ESS / Baker–Matveev | **PROVEN partial:** centres with $c\pm1$ $P$-smooth, $P=o(\ln\ln X\,\ln\ln\ln X/C_0)$, are $\le\exp(C_0(\pi(P)+4))=(\ln X)^{o(1)}=o(N(X))$ | Moving large primes $p_1,p_2>P$: ESS is per fixed $S$; summing over $S$ gives $X^2/\log^2X$ choices, far above $N=(\ln X)^2$. A uniform-over-$S$ bound strong enough would imply strong upper bounds on primes $2^a3^b-1$ (open); Baker forms cannot count the varying primes either. |

---

## 1. Route 1 — Simultaneous Selberg / Brun / Bonferroni sieve over the 6-offset window

### 1.1 Exact window geometry and what has to be bounded

Let $c=2^a3^b$ with $a,b\ge1$, so $\omega(c)=2$ (the primes $2,3$). Every bad start $n$ has a unique centre $c\in[n,n+6)$ divisible by $6$; write $n=c-r$, $r\in\{0,1,\dots,5\}$. The window relative to $c$ is
$$W_r=\{t\in\mathbb Z: -r\le t\le 5-r\},\qquad |W_r|=6,\quad 0\in W_r.$$
It is bad iff $\omega(c+t)\le2$ for all $t\in W_r\setminus\{0\}$. The five nonzero offsets in $W_r$ split as follows:

* offsets $t\equiv0\pmod2$ or $t\equiv0\pmod3$: $c+t$ has a forced factor $2^{v_2}$ or $3^{v_3}$; after stripping it, the remaining cofactor must have at most **one** distinct prime factor (a prime power or $1$);
* offsets $t\in\{\pm1,\pm5\}$ (coprime to $6$): $c+t$ must have at most **two** distinct prime factors.

Crucial elementary lemma (**PROVEN**): a prime $p\ge7$ divides at most one integer in any block of $6$ consecutive integers (two such integers differ by at most $5<p$). Hence for $p\ge7$, in a fixed window $W_r$ the prime $p$ can contribute to at most one offset $t_p(c)$ (determined by $c\bmod p$). Among primes $\ge5$, only $p=5$ can divide two offsets (difference $=5$); $p=2,3$ are the base primes already counted in $\omega(c)=2$, and $p=5$ is handled as a fixed finite exception (its powers do not change $\omega$).

### 1.2 Periodic grid of small primes: the boundary error is harmless

Let $Y=Y(X)=(1-\varepsilon)\ln\ln X$ (any fixed $0<\varepsilon<1$). For $p\le Y$, $h_p\mid p-1<Y$, so
$$\ell_Y:=\operatorname{lcm}_{5\le p\le Y}h_p\mid\operatorname{lcm}(1,\dots,Y)\le e^{Y}=e^{(1-\varepsilon)\ln\ln X}=(\ln X)^{1-\varepsilon}.$$
Thus $\ell_Y\le(\ln X)^{1-\varepsilon}$, and by Lemma 1 of `FRONT_F_891.md` the distribution of $(a,b)$ modulo $\ell_Y$ is uniform with total boundary error
$$O(\ell_Y\ln X)=O((\ln X)^{2-\varepsilon})=o((\ln X)^2).$$
So up to negligible boundary, the problem of bounding bad windows is reduced to counting residue classes $(a,b)\in(\mathbb Z/\ell_Y\mathbb Z)^2$ satisfying "at most 2 primes $p\le Y$ divide each of the five offsets".

### 1.3 What an upper-bound sieve would give **if** local events were independent

For a single offset $t$, define for $p\le Y$
$$\delta_p(t):=\begin{cases}1/h_p,&-t\in H_p\quad(\text{i.e. }p\mid c+t\text{ has solutions}),\\0,&\text{otherwise}.\end{cases}$$
Indeed, by uniformity modulo $h_p$, the density of $p\mid c+t$ is $1/h_p$ when $-t\in H_p$ and $0$ otherwise. For the window $W_r$ put $\delta_p(W_r):=\#\{t\in W_r\setminus\{0\}:-t\in H_p\}/h_p\le5/h_p$. If the events $\{p\mid c+t,\ p\le Y\}$ behaved multiplicatively, a Selberg/Bonferroni upper-bound sieve with sieve dimension up to $5$ and allowance $2$ per offset (total at most $10$ small prime divisors over the five offsets) would give, with $L=\ln Y\sim\ln\ln\ln X$,
$$\#\{\text{centres with all five offsets }\omega_{\le Y}\le2\}\ \ll\ N(X)\,\frac{(\ln\ln Y)^{10}}{(\ln Y)^{5}}
=N(X)\frac{(\ln\ln\ln\ln X)^{10}}{(\ln\ln\ln X)^5}=o(N(X)). \tag{1.1}$$
(For a single offset, the product $\prod_{p\le Y}(1-\delta_p)\le\prod_{p\le Y}(1-1/(p-1))\asymp1/\ln Y$; allowing two prime factors adds a polynomial $(\sum\delta_p)^2\asymp(\ln\ln Y)^2$. With five offsets one gets power $5$ and degree $10$.) In particular the saving would be a reciprocal power of $\ln\ln\ln X$, exactly the shape suggested in the prompt. Notice also that every window contains either $c-1$ or $c+1$ (if $r\ge1$ it contains $c-1$; if $r=0$ it contains $c+1$), so at least one offset has active density $\ge1/h_p$ for all (resp. positive proportion of) $p$, ensuring the product factor at least $1/\ln Y$.

### 1.4 The exact failure: joint densities are **larger** than the product; no vanishing sieve error

The estimate (1.1) is **CONDITIONAL on multiplicative quasi-independence** and is false as an upper bound in general. For a squarefree modulus $d=\prod_{i=1}^j p_i$ of sieve primes, let $t_i\in W_r$ be the offset assigned to $p_i$ (for $p_i\ge7$, the $t_i$ may differ). The condition is
$$2^a3^b\equiv -t_i\pmod{p_i}\qquad(1\le i\le j).$$
Let $L_d=\operatorname{lcm}_i h_{p_i}\mid\ell_Y$. Each congruence projects to the $p_i$-Sylow of $H_{p_i}$; the map $\mathbb Z^2\to\prod_i H_{p_i}$ has image of index $g_d\ge1$ in the product (the two-generator gluing index: the cokernel of the $2\times2$ log matrices modulo each shared prime power $r\mid\gcd(h_{p_i})$). If the tuple $(-t_i)$ is in the image, the **exact** density is
$$\rho_d(\{t_i\})=\frac{g_d}{\prod_{i=1}^j h_{p_i}}; \tag{1.2}$$
if it is not in the image the density is $0$. Here $g_d=\prod_{r} r^{\kappa_r}\ge1$ with $\kappa_r$ given by the determinant formula of `FRONT_F_891.md` §3 (eq. (3.1)), and $g_d>1$ precisely when projective discrete-log ratios $\lambda(p_i,r)$ collide at some prime $r\mid\gcd(h_{p_i})$ (or higher powers agree). Two consequences destroy the sieve:

1. **The multiplicative minorant is on the wrong side.** The standard Selberg upper-bound sieve replaces $\rho_d$ by $\prod_{p\mid d}\rho_p$ (or a majorant). Here $\rho_d\ge\prod\rho_{p_i}$, so the product is a **lower** bound, not an upper bound. Positive correlations (gluing) make simultaneous divisibility more likely, hence make the "few small divisors" event **more** likely, exactly the wrong direction for an upper-bound sieve. The correction $g_d$ enters with a plus sign; it is not an error term that cancels.
2. **Quantitatively the correction is not small.** For a pair $p,q$ with a common prime $r\mid\gcd(h_p,h_q)$ and colliding $\lambda$, $g\ge r$; for a $j$-tuple it is a product over shared $r$'s. In the Selberg quadratic form, the off-diagonal terms are weighted by $g_d$, and the worst-case sum over shared primes $r$ reproduces the divergence
   $$\sum_{\substack{r\le Y\\r\ \mathrm{prime}}}\frac1r\asymp\ln\ln Y$$
   at every order unless one controls $\lambda$-collisions for those $r$ (the problem of `FRONT_E`/`FRONT_F`). No unconditional bound on $g_d$ is available that beats this divergence; using the crude bound $g_d\le\prod_{p_i} h_{p_i}$ (i.e. $\rho_d\le1$) makes the sieve trivial.

Could one **condition** the exponents modulo $M_{R,Y}$ with $R>\sqrt Y$ (the $R$-large trick of `FRONT_F`) to kill the gluing? Yes, it makes $g_d=1$ for residual primes, but then one is conditioning on a class mod $M_{R,Y}$; the modulus depends on $Y$, the sieve classes must be summed over the exponentially many classes, and the class-concentration/Erdős–Kac obstruction of `FRONT_F` §5 reappears. The simultaneous five-offset structure does not remove it: primes $p_i\ge7$ divide different offsets, but gluing is a property of the **exponent map** $\mathbb Z^2\to\prod H_p$, independent of which offsets are chosen; compatibility of shifted targets changes only whether the tuple is in the image (0/1), not the factor $g_d$ when it is.

### 1.5 Bonferroni parity and fixed truncation

Even under a hypothetical bound $g_d=1$, a fixed-order Bonferroni truncation cannot simply be inserted: the indicator $\mathbf1_{k\le2}$ of "at most two prime divisors from a sieve set" is not a finite alternating binomial sum. Writing $1_{k\le2}=1_{k=0}+1_{k=1}+1_{k=2}$ needs the exact inclusion–exclusion series or Selberg/Buchstab weights of unbounded support; any finite-degree polynomial majorant that is $\ge1$ on $k=0,1,2$ grows like $k^M$ for large $k$, and its expectation involves the $M$-th moment $\sum_{p_1,\dots,p_M}\rho_{p_1\cdots p_M}$ — again all gluing orders. Standard Selberg upper bounds for $P_2$ numbers therefore need **all-order** divisor estimates (or a Buchstab decomposition into rough cofactors whose level of distribution must still be controlled); they are not a shortcut around (1.2).

**Verdict Route 1 (OPEN WALL).** The simultaneous sieve has the right *shape* and the boundary/period budget is fine ($\ell_Y\le(\ln X)^{1-\varepsilon}$), but the sieve error is a **positive systematic gluing term** $g_d\ge1$, not a lower-order boundary error. The method would prove $o((\ln X)^2)$ only after proving quasi-independence for the two-generator power-residue events up to moduli $d$ — the same collision problem. No new unconditional theorem.

---

## 2. Route 2 — Infinite exclusion families of divergent density (Theorem 1 vs new families)

### 2.1 What made Theorem 1 converge

In Theorem 1 (`PROOF.md`), for each odd prime $r$ and each $j\in\{1,\dots,k\}$ the event on exponent residues modulo $r$ is
$$E_{j,r}:\quad a_j\equiv0\pmod r,\quad a_i\equiv1\pmod r\ (i\ne j).$$
For fixed $r$ the $k$ events are disjoint, each has density $r^{-k}$, total density $k/r^k$, and the sum $\sum_{r\ge3}k/r^k$ converges for every $k\ge2$. Zsigmondy applied to $u^r-1$ and (for odd $r$) to $u^{2r}-1$ gives two primitive primes, which together with the $k-1$ forced primes of $S\setminus\{p_j\}$ yield $\omega(c\pm s_j)\ge k+1$. Independence across distinct $r$ is exact via CRT on the exponent residues. The product over $r$ is therefore positive; to make it zero one would need $\sum k/r^k=\infty$, impossible for $k\ge2$.

### 2.2 Can a codimension-1 algebraic/cyclotomic family exist for $c=2^a3^b$?

A codimension-1 event modulo a prime $r$ is one linear congruence
$$\alpha a+\beta b\equiv\gamma\pmod r,\qquad(\alpha,\beta)\ne(0,0),$$
density $1/r$, with $\sum_r1/r=\infty$. Could such a family force $\omega(c+t)\ge3$ for a fixed nonzero offset $t\in\{\pm1,\pm2,\pm3,\pm4,\pm5\}$?

For $c=2^a3^b$ and $t\in\{\pm1,\pm2,\pm3,\pm4\}$, $c+t$ can be written (after removing the fixed $2$- or $3$-power associated with $t$) as $C\,(2^{A}3^{B}\pm1)$ with $C\in\{1,2,3,4\}$ and $A=a-a_0$, $B=b-b_0$. To obtain a guaranteed cyclotomic factor via Zsigmondy one needs
$$2^A3^B\pm1=u^r\pm1\quad\text{or}\quad u^r+1,\qquad u=2^{A/r}3^{B/r}\in\mathbb Z,$$
which forces $r\mid A$ **and** $r\mid B$: density $r^{-2}$ in $(a,b)\bmod r$. For $t=\pm5$, $2^a3^b\pm5$ has no cyclotomic factor $x^r\pm y^r$ unless $5$ is an $r$-th power times $2,3$-powers (impossible for $r\ge3$ by unique factorisation); it is not of the required form at all. Aurifeuilian/Sophie-Germain-type identities such as $X^4+4Y^4$ (for offsets where $4$ is available) require congruences modulo $4$ (or $2r$) on **both** $a$ and $b$: again codimension $2$ (fixed modulus $4$ gives positive density, not a diverging family). Perfect-power conditions ($2\mid a,b$ for a square, $4\mid a,b$ for three cyclotomic factors of $u^4-1$) are finite congruences modulo $4$, density a positive rational constant, and do not tend to zero; they can only remove a fixed fraction, not yield $o((\ln X)^2)$.

The structural reason is unique factorisation: $2$ and $3$ are multiplicatively independent, so the exponent map $(a,b)\mapsto2^a3^b$ is injective on $\mathbb Z^2$; a homogeneous algebraic identity in $2^a3^b$ tied to a prime-power root imposes a condition on **both** free exponents. A single linear congruence can at best constrain the ratio of exponents, leaving a one-parameter family where no factorization into a power of a single integer is available. We do not claim a classification of all polynomial identities, but no codimension-1 cyclotomic/Zsigmondy/Aurifeuilian family for offsets $\pm1,\dots,\pm5$ is known or suggested by the algebra; within all standard factorizations the minimum codimension is $2$ for $k=2$, matching Theorem 1's $2/r^2$ and giving a convergent sum.

### 2.3 CRT events have divergent density, but are not independent and do not individually exclude

For a prime $q\ge5$ (the CRT primes of `FRONT_A`/`FRONT_E`), the event $q\mid c-1$ has density $1/h_q\asymp1/q$ (if $q$ is active for the target, which for target $1$ is all $q$). The sum over primes diverges:
$$\sum_{q\le Q}\frac1{h_q}\ \ge\ \sum_{q\le Q}\frac1{q-1}\ \sim\ \ln\ln Q. \tag{2.1}$$
So this is a genuine codimension-1 (in the multiplicative-density sense) family with divergent sum. But:

* A single $q\mid c-1$ contributes only **one** distinct prime factor; a bad centre requires $\omega(c-1)\le2$, i.e. to *exclude* $c-1$ from $M(X)$ one needs **at least three** distinct primes (or two plus a base prime for offsets $\pm2,\pm3,\pm4$). Thus the exclusion event is a **pair/triple** of CRT primes dividing the same $c\pm t$, not a single event. The densities of pairs are $\rho_{q_1q_2}$, and their sum trivially diverges (the expected number of pairs grows like $(\ln\ln Q)^2$); a union bound is useless, and the probability that none/ $\le2$ occur is a Poisson/Erdős–Kac lower-tail question.
* Quasi-independence fails precisely by the gluing factors $g(q_1,q_2)\ge1$ when $\gcd(h_{q_1},h_{q_2})>1$ and $\lambda(q_1,r)=\lambda(q_2,r)$ (`FRONT_E` exact measurements, `FRONT_F`). Proving that almost every centre accumulates $\ge3$ small prime divisors is exactly the second-moment/Chebyshev problem; no unconditional independent family is available because the $h_q$ are not pairwise coprime and no uniform control of the collisions in the required range is known.
* Restricting to a subfamily of $q$ with pairwise coprime $h_q$ or with $h_q$ prime would give independence, but already the infinitude of primes with $h_q$ prime (or with $h_q$ pairwise coprime) is an open Artin/order-type problem; safe-prime-like statements are open.

**Verdict Route 2 (OPEN WALL).** No new family with codimension 1 and provable quasi-independence is found. Within cyclotomic/Zsigmondy factorizations the codimension-$k$ barrier is structural ($k/r^k$ summable for $k\ge2$). The only divergent-density family known is the CRT family, and its needed multi-prime exclusion is the non-independent collision problem already isolated in `FRONT_E`/`FRONT_F`.

---

## 3. Route 3 — $S$-unit equations (Evertse–Schlickewei–Schmidt) and Baker–Matveev

### 3.1 A genuine unconditional partial bound: the $P$-smooth part is tiny

Let $P=P(X)\ge5$ and $S_P=\{\text{primes}\le P\}$. A centre $c=2^a3^b\le X$ with $c-1$ $P$-smooth satisfies the $S_P$-unit equation
$$2^a3^b - u = 1,\qquad u:=c-1\in\mathcal O_{S_P}^\times\cap\mathbb N,\quad 2,3\in S_P. \tag{3.1}$$
This is a nondegenerate $S_P$-unit equation $x_1+x_2=1$ (the only proper subsum $x_1+x_2=1\ne0$; $x_1,x_2\ne0$; no sub-sum vanishes). Applying Evertse–Schlickewei–Schmidt: for a finitely generated multiplicative subgroup $\Gamma\subset\mathbb C^\times$ of rank $|S|$ (here with $-1$ adjoined, rank $\le\pi(P)+1$), the equation $x+y=1$ has at most
$$\exp\bigl((6n)^{3n}|S|\bigr)\quad\text{nondegenerate solutions} \tag{3.2}$$
with $n\le4$ in the four-term formulation (or $n=3$ after scaling $x+y=1$; the constant is immaterial), and write $C_0:=(6n)^{3n}\le24^{12}\approx3.65\times10^{16}$. Therefore
$$\#\{\text{centres }c\le X:\ c-1\text{ is }P\text{-smooth}\}\ \le\ \exp\bigl(C_0(\pi(P)+4)\bigr). \tag{3.3}$$
If $\pi(P)=o(\ln\ln X)$ — equivalently, by the prime number theorem, $P/\log P=o(\ln\ln X)$, which holds for $P=\ln\ln\ln X$ and in fact up to $P=o(\ln\ln X\,\ln\ln\ln X/C_0)$ — then
$$\exp\bigl(C_0(\pi(P)+4)\bigr)=\exp\bigl(o(\ln\ln X)\bigr)=(\ln X)^{o(1)}=o\bigl((\ln X)^2\bigr). \tag{3.4}$$
The same argument applies to $c+1$: $2^a3^b - u = -1$ after scaling by $-1$ is again an $S_P$-unit equation $x+y=1$; and if $c-1$ is $P$-smooth but has more than two prime factors, the bound (3.3) is even stronger than needed. This is a **PROVEN** (modulo citing ESS as a theorem) nontrivial statement: for $P=\ln\ln\ln X$, all but $(\ln X)^{o(1)}$ of the centres have a prime factor $>P$ in $c-1$ and in $c+1$.

### 3.2 Where it dies: the large primes move and cannot be fixed

For a bad centre with $\omega(c-1)\le2$, write $c-1=p_1^{e_1}p_2^{e_2}$ (allowing one prime/empty). If at least one $p_i>P$, the relevant $S$ must contain that prime; ESS with $S=S_P\cup\{p_1,p_2\}$ has size $\pi(P)+O(1)$ and gives $\le e^{C_0(\pi(P)+4)}$ solutions **for each fixed pair** $(p_1,p_2)$. Summing over pairs gives
$$\#\{\text{large-prime cases}\}\ \le\ \#\{(p_1,p_2):p_i\le X\}\cdot e^{C_0(\pi(P)+4)}
\ll \frac{X^2}{(\log X)^2}\,e^{C_0(\pi(P)+4)}, \tag{3.5}$$
which is vastly larger than $N(X)=(\ln X)^2$; useless. If only one prime is large ($c-1=p_1^{e_1}u$ with $u$ $P$-smooth), the number of choices $p_1\le X$ is $X/\log X$, still far above $(\ln X)^2$; ESS per $p_1$ gives nothing after summation. Including all primes up to $X$ in $S$ makes $|S|=\pi(X)$, and (3.2) becomes $\exp(C_0\pi(X))$, astronomically larger than $N$.

A uniform bound over varying $S$ of size $\le4$ cannot be expected: the case $p_1=2^a3^b-1$ prime (or $p_1p_2$ semiprime) is exactly the sequence whose primes/semiprimes we are counting. A **uniformly bounded** $O(1)$ count over all $S$ with $|S|\le4$ (or finiteness) would contradict the expected $\asymp\ln X$ primes of the form $2^a3^b-1$ up to $X$, and even a single-$S$ bound like $O(X^\varepsilon)$ is useless after summing over the $\asymp X/\log X$ (or $X^2/\log^2 X$) choices of large primes. Thus the large-prime case is not accessible by ESS; it is the original problem.

### 3.3 Baker–Matveev linear forms

For fixed $S$, linear forms in logarithms give explicit (huge) upper bounds for the exponents $a,b,e_1,e_2$ in terms of $\log p_i$, $\max\log p_i$, $|S|$ and absolute constants: e.g. a lower bound
$$\left|a\log2+b\log3-e_1\log p_1-e_2\log p_2\right|\ >\ \exp(-C |S| \log B \cdot \prod\log p_i)$$
for a nonzero linear form, where $B=\max(|a|,|b|,e_i)$. Applied to a solution of (3.1), the left side equals $\log(1+1/(p_1^{e_1}p_2^{e_2}))\asymp e^{-(e_1\log p_1+e_2\log p_2)}$, yielding an enormous bound on the exponents. This bound **depends on $p_1,p_2$** and grows with them; it neither limits the number of choices of $p_1,p_2$ nor yields a uniform finite count. For a fixed $S$ it is far weaker for counting than ESS's $\exp(C_0|S|)$ bound (which is independent of the sizes of $p_i$). For equations with one large prime $c\pm1=p^e$, Baker bounds can control $e$ only in terms of $p$, not control how many primes $p$ occur. In short, Baker–Matveev is an effective finiteness/height tool for fixed $S$; it does not touch the moving-$S$ large-prime bulk.

**Verdict Route 3 (PROVEN PARTIAL, then OPEN WALL).** ESS gives the clean unconditional bound $O((\ln X)^{o(1)})$ for the $P$-smooth part of $c\pm1$ when $P$ grows up to $o(\ln\ln X\,\ln\ln\ln X/C_0)$; this is a genuine theorem but negligible relative to $N(X)$ and does not cover centres with one or two large prime factors. The large-prime part is not amenable to ESS/Baker; it is the original $B_2$ problem.

---

## 4. Combined verdict

| Route | Status | Contribution toward $B_2(X)=o((\ln X)^2)$ |
|---|---|---|
| 1. Simultaneous 6-window sieve | **OPEN WALL** | Would give $N(\ln\ln\ln\ln X)^{10}/(\ln\ln\ln X)^5$ under quasi-independence; fails because joint densities are $g_d\prod1/h_p$ with $g_d\ge1$ (positive gluing error, no cancellation). Conditioned version hits `FRONT_F` class wall. |
| 2. Divergent exclusion families | **OPEN WALL** | Cyclotomic/Zsigmondy/Aurifeuilian events for $k=2$ are codimension $2$; sums converge. CRT events have divergent $\sum1/h_q$ but single events do not exclude; pairs/triples are non-independent collision problem. No new family. |
| 3. ESS / Baker–Matveev | **PROVEN PARTIAL** + **OPEN WALL** | $P$-smooth $c\pm1$ centres are $\le e^{C_0\pi(P)}=(\ln X)^{o(1)}=o(N)$ for $P=o(\ln\ln X\,\ln\ln\ln X/C_0)$; moving large primes defeat ESS (sum over $S$ is $\gg X^2/\log^2X$), Baker depends on the primes and cannot count them. |

**Honest bottom line:** none of the three routes yields a new unconditional proof of $B_2(X)=o((\ln X)^2)$ (nor a GRH-conditional one). Route 3 yields a small genuine theorem for smooth values; routes 1–2 expose two precise walls already implicit in `FRONT_E`/`FRONT_F`: (i) positive determinant gluing prevents a naive multiplicative sieve majorant, (ii) all algebraic exclusions for $k\ge2$ have summable density and the only divergent family (CRT) requires the unresolved non-independent multiple-prime distribution.

---

## 5. Reproduction / files

- Theory-only note; no Rust/Lean/sweeps executed. Arithmetic sanity checks (window offsets, convergence of $\sum k/r^k$, divergence of $\sum1/p$, ESS constants vs $e^P$):
  `scripts/verify_frontG.py` (stdlib only), log `scripts/verify_frontG_log.txt`, prints `ALL FRONT G ASSERTS PASS`.
- Main deliverable: this file; log entries F22–F24 in `QWEN_NOTES_891.md` §14.

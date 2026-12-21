# Front E — The 2-generator second moment: exact $\lambda(q,p)$ collision measurements up to $Q = 10^8$

*(2026-12-21 continuation. Companion to `PROOF.md` "Research Remark" and `FRONT_A_891.md` / `FRONT_D_891.md`. Status labels throughout: **UNCONDITIONAL THEOREM** / **CONDITIONAL** / **NUMERICAL EVIDENCE** / **HEURISTIC**.)*

## 0. Summary (honest one-paragraph verdict)

We reconstructed and precisely defined the "2-generator correlation ratio" from `PROOF.md`, re-derived its old $Q=10^5, D=23$ headline (`0.014456...` exact vs the quoted `0.01445`), and measured **every** ratio $\lambda(q,p) = \log_4(9) \in \mathbb{P}^1(\mathbb{F}_p)$ for the set
$$S(Q,D)=\{q\text{ prime}: 3<q\le Q,\ q\equiv 3\pmod 4,\ (q-1)/2\text{ has no odd prime factor}\le D\}$$
up to **$Q=10^8$** ($628{,}068$ primes $q$; $1{,}117{,}134$ active $(q,p)$ incidences, plus $122$ inactive, and $34{,}751{,}547$ colliding pairs checked). Splitting the primes $p>D$ at $( \ln Q)^2$ and $Q^{1/2}$:
- In the **small range** $p\le (\ln Q)^A$ ($A=2$), collisions agree with the random model $\mathbb{P}^1(\mathbb{F}_p)$ to $0.03\%$ at $Q=10^8$ ($z=-1.77$ over $1.64\times10^9$ pair tiles).
- In the **medium range** $(\ln Q)^2 < p \le Q^{1/2}$, collisions agree with the random model at every $Q$ (at $Q=10^8$: $134{,}076$ actual vs $133{,}686.9$ expected, ratio $1.0029$, $z=+1.07$).
- In the **large range** $p > Q^{1/2}$, the few expected collisions are also consistent with random ($88$ actual vs $98.06$ expected, $z=-1.02$; no collision structure).

The exact weighted correlation ratio **decreases slowly** ($0.014456 \to 0.013086 \to 0.012913 \to 0.012715$ at $Q=10^5,10^6,10^7,10^8$) while the crude $\gcd$-ratio **grows** ($0.48546 \to 0.62277 \to 0.74016 \to 0.83778$), reproducing the qualitative 2-generator cancellation; a $D$-scan at $Q=10^6$ gives $R_{\rm exact}=0.01994, 0.01309, 0.00342, 0.00134$ for $D=13,23,47,89$ (consistent with the $O(1/D)$ heuristic).

**What this is and is not.** The computations are exact finite facts (**NUMERICAL EVIDENCE**, exact for every listed $Q$; the discrete logs are exact, asserted in code). They do **not** prove any bound on colliding pairs for medium primes $p$. Section 6 explains why no known theorem fills that range: the collision condition is a degree-$p(p-1)$ Kummer/Chebotarev condition for primes $q\equiv 1\pmod p$, and standard tools (Bombieri–Vinogradov, Brun–Titchmarsh, GRH-effective Chebotarev, Bourgain–Konyagin sum-product, Pappalardi/Kurlberg–Pomerance order bounds, Artin surveys) control different or strictly smaller ranges. **The wall toward $o((\ln X)^2)$ is unchanged.**

---

## 1. Exact definitions

### 1.1 The prime set $S(Q,D)$ and the image subgroup

For an odd prime $q$ and $p$ an odd prime dividing $m_q := (q-1)/2$, the squares subgroup $H_q = (\mathbb{F}_q^\times)^2$ is cyclic of order $m_q$. Let $e = v_p(m_q)$ and let $g$ be any generator of the $p$-Sylow subgroup $H_q[p] \cong \mathbb{Z}/p^e\mathbb{Z}$. Define
$$A_{q,p} := 4^{m_q/p^e} \bmod q,\qquad B_{q,p} := 9^{m_q/p^e} \bmod q,$$
and write $A_{q,p}=g^{u}$, $B_{q,p}=g^{v}$ with $u,v\in \mathbb{Z}/p^e\mathbb{Z}$ (both discrete logs computed by BSGS and asserted against $g^u=A$, $g^v=B$).

Let
$$M_q := |\langle 4,9\rangle \bmod q| \;\Big|\; m_q,\qquad e'(q,p):=v_p(M_q)=e-\min(v_p(u),v_p(v),e).$$
- If $e'(q,p)\ge 1$ we call $(q,p)$ **active**, put $s:=p^{e-e'(q,p)}$ (correcting the exponent when $4$ or $9$ does not generate the full $p$-Sylow), and use the reduced logs $u':=u/s,\ v':=v/s\bmod p^{e'(q,p)}$, at least one of which is a unit. The projective ratio is
  $$\lambda(q,p):=[u':v']\in\mathbb{P}^1(\mathbb{F}_p),\qquad\text{i.e. }\lambda=v'/u'\bmod p\text{ if }u'\not\equiv0\pmod p,\ \infty\text{ otherwise}.$$
- If $e'(q,p)=0$, the $p$-Sylow is invisible in $\langle 4,9\rangle$; we call $(q,p)$ **inactive** and count it separately. (Inactive incidences are rare: $0$ up to $Q=10^6$, $10$ at $Q=10^7$, $122$ at $Q=10^8$ out of $1{,}117{,}256$ total incidences.)

Since $q\equiv3\pmod4$ makes $q-1=2m_q$ with $m_q$ odd, and $(q-1)/2$ has no odd prime factor $\le D$, every active prime $p$ automatically satisfies $p>D$. Note that $\lambda(q,p)=t\in\mathbb{F}_p$ is equivalent to
$$(9/4^t)^{(q-1)/(2p)}\equiv 1\pmod q,$$
i.e. to $9/4^t$ being a $p$-th power in the squares subgroup modulo $q$ (equivalently in $\mathbb{F}_q^\times$); this is the Kummer/Chebotarev form used in §6. Also note $M_q=m_q$ for all $q$ up to $Q=10^6$; only $10/122$ exceptions appear at $Q=10^7/10^8$.

### 1.2 Local gluing factor, exact and crude correlation ratios

For a pair $q_1,q_2\in S(Q,D)$ and an active prime $p$ dividing both $M_{q_1},M_{q_2}$, put $e_i'=v_p(M_{q_i})$. The joint map $(a,b)\mapsto (4^a9^b\bmod q_1,4^a9^b\bmod q_2)$ on the $p$-Sylow parts is, after choosing generators, the matrix
$$\begin{pmatrix} u_1' & v_1'\\ u_2' & v_2'\end{pmatrix} : \mathbb{Z}^2 \longrightarrow \mathbb{Z}/p^{e_1'}\mathbb{Z}\times\mathbb{Z}/p^{e_2'}\mathbb{Z}.$$
Its cokernel has order $G_p(q_1,q_2)=p^{k_p}$ where (with $v_p(0)=\infty$)
$$k_p=\min\Big(v_p(u_1'v_2'-v_1'u_2'),\ e_1'+v_p(u_2'),\ e_2'+v_p(u_1'),\ e_1'+v_p(v_2'),\ e_2'+v_p(v_1'),\ e_1'+e_2'\Big).$$
Equivalently, the four middle terms are determinants with the modulus columns $(p^{e_1'},0)$ and $(0,p^{e_2'})$; see `PROOF.md` §Research Remark. Key exact facts:
$$\lambda(q_1,p)=\lambda(q_2,p)\iff v_p(u_1'v_2'-v_1'u_2')\ge 1\iff G_p>1,$$
and otherwise $G_p=1$. Thus the only primes $p$ that can create excess correlation are **collisions of $\lambda(\cdot,p)$**.

Define
$$G_{\rm exact}(q_1,q_2):=\prod_{\substack{p\mid \gcd(M_{q_1},M_{q_2})\\ p\ \mathrm{active}}} G_p(q_1,q_2),\qquad G_{\rm crude}(q_1,q_2):=\gcd(M_{q_1},M_{q_2})=\prod_p p^{\min(e_1',e_2')}.$$
The weighted correlation ratios are
$$R_{\rm exact}:=\frac{\displaystyle\sum_{q_1<q_2}\frac{G_{\rm exact}(q_1,q_2)-1}{M_{q_1}M_{q_2}}}{\displaystyle\sum_{q_1<q_2}\frac{1}{M_{q_1}M_{q_2}}},\qquad
R_{\rm crude}:=\frac{\displaystyle\sum_{q_1<q_2}\frac{G_{\rm crude}(q_1,q_2)-1}{M_{q_1}M_{q_2}}}{\displaystyle\sum_{q_1<q_2}\frac{1}{M_{q_1}M_{q_2}}}.$$
(The weight $1/(M_{q_1}M_{q_2})$ is the density of hitting a specified pair of residues in the product of the two image subgroups. The denominator is computed in closed form $((\sum 1/M)^2-\sum1/M^2)/2$; the crude numerator is computed by the identity $\gcd(a,b)-1=\sum_{d\mid a,b,\ d\ge2}\varphi(d)$; the exact numerator only visits pairs with $G_{\rm exact}>1$, i.e. $\lambda$-collisions.)

### 1.3 Random model and colliding-pair statistics

For a fixed $p$ with $n_p$ active incidences in $S(Q,D)$, if the values $\lambda(q,p)$ behaved as i.i.d. uniform elements of $\mathbb{P}^1(\mathbb{F}_p)$ (size $p+1$), then the number of unordered colliding pairs among those $n_p$ values would have
$$\mathbb{E}[H_p]=\frac{\binom{n_p}{2}}{p+1},\qquad
\mathrm{Var}[H_p]=\binom{n_p}{2}\frac{p}{(p+1)^2}.$$
We report, per range:
- $p$-count: number of distinct active primes $p$ in the range;
- incidences: $\sum n_p$;
- pair tiles: $\sum_p \binom{n_p}{2}$ (pairs sharing an active $p$);
- collisions: $\sum_p H_p$, where $H_p=\sum_{\ell}\binom{c_{p,\ell}}{2}$ over the $\lambda$-fibres ($c_{p,\ell}$ values equal to $\ell\in\mathbb{P}^1(\mathbb{F}_p)$);
- expected: $\sum_p \binom{n_p}{2}/(p+1)$;
- $z=(\text{collisions}-\text{expected})/\sqrt{\sum\mathrm{Var}}$ (descriptive; events for different $p$ are not independent because the same pair can share several primes, so $z$ is a diagnostic, not a theorem);
- local $R_{\rm exact},R_{\rm crude}$ contributions from pairs processed at $p$.

---

## 2. Reproduction of the old $Q=10^5$, $D=23$ headline

At $Q=10^5$, $D=23$: $|S|=1040$ primes $q$; there are $4570$ pairs with a common active prime; $94$ pairs have $G_{\rm exact}>1$ (i.e. collide at some $p$). Our exact computation gives
$$R_{\rm exact}=0.014456104876\ldots,\qquad R_{\rm crude}=0.485462930688\ldots$$
The earlier note quoted `0.01445` exact and `0.4848` crude. The exact value agrees with `0.01445` to the quoted precision; our reconstructed crude value differs by $0.00066$ ($0.14\%$). The old script that produced `0.4848` is not in the repository, so we cannot certify the old rounding/convention; the definition in §1.2 is explicit, matches the exact headline, and is what all new computations use. This minor discrepancy is recorded as an **audit note** (not silently "corrected"). At $Q=10^5$ the split is clean: small $23$ primes / $400$ incidences / $4009$ pair tiles; medium $33/159/389$; large $746/855/174$.

---

## 3. Exact measurements up to $Q=10^8$ ($D=23$, $A=2$)

Thresholds: $(\ln Q)^2 = 132,190,259,339$ and $Q^{1/2}=316,1000,3162,10000$ for $Q=10^5,10^6,10^7,10^8$ respectively. We choose $A=2$ because it is the largest integer exponent for which $(\ln Q)^A < Q^{1/2}$ at all these heights (already $(\ln 10^6)^3 = 2636 > 1000$). Thus the medium range is nonempty and genuinely separated from the large primes.

### 3.1 Collision counts vs random model, by range

| $Q$ | range | $p$-count | incidences | pair tiles | collisions | expected | $z$ | actual/exp |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| $10^5$ | small | 23 | 400 | 4,009 | 92 | 88.08 | $+0.42$ | 1.0445 |
| $10^5$ | medium | 33 | 159 | 389 | 2 | 2.06 | $-0.04$ | 0.9690 |
| $10^5$ | large | 746 | 855 | 174 | 0 | 0.36 | $-0.60$ | 0 |
| $10^6$ | small | 33 | 3,741 | 286,336 | 6,301 | 6,279.98 | $+0.27$ | 1.0033 |
| $10^6$ | medium | 126 | 2,300 | 25,399 | 76 | 81.62 | $-0.62$ | 0.9312 |
| $10^6$ | large | 5,207 | 7,012 | 4,752 | 3 | 2.74 | $+0.16$ | 1.0960 |
| $10^7$ | small | 46 | 36,039 | 21,493,334 | 458,529 | 458,589.80 | $-0.09$ | 0.9999 |
| $10^7$ | medium | 391 | 26,161 | 1,432,301 | 3,203 | 3,118.35 | $+1.52$ | 1.0271 |
| $10^7$ | large | 38,227 | 58,038 | 90,763 | 11 | 15.14 | $-1.06$ | 0.7266 |
| $10^8$ | small | 59 | 339,273 | 1,642,341,869 | 34,617,383 | 34,627,655.24 | $-1.77$ | 0.9997 |
| $10^8$ | medium | 1,161 | 284,092 | 83,596,226 | 134,076 | 133,686.94 | $+1.07$ | 1.0029 |
| $10^8$ | large | 291,754 | 493,769 | 1,876,719 | 88 | 98.06 | $-1.02$ | 0.8974 |

Total collisions over all ranges: $6{,}380$ vs $6{,}364.3$ ($z=+0.20$) at $Q=10^6$; $461{,}743$ vs $461{,}723.3$ ($z=+0.03$) at $Q=10^7$; $34{,}751{,}547$ vs $34{,}761{,}440.2$ ($z=-1.70$) at $Q=10^8$. **Every range is statistically indistinguishable from the uniform $\mathbb{P}^1(\mathbb{F}_p)$ model at the few-percent level.** The largest per-prime deviations at $Q=10^8$ are small in absolute terms (e.g. the small-range maximum is $+516.2$ on $p=43$, where there are $\sim 1.3\times10^5$ expected collisions; medium maximum $+95.2$ on $p=509$; large-range collisions occur only where $\binom{n_p}{2}\sim1$, and $88$ vs $98$ is within Poisson noise).

### 3.2 The exact vs crude correlation ratios

| $Q$ | $\lvert S(Q,23)\rvert$ | $R_{\rm exact}$ | $R_{\rm crude}$ | pairs with $G_{\rm exact}>1$ |
|---:|---:|---:|---:|---:|
| $10^5$ | 1,040 | 0.014456105 | 0.485462931 | 94 |
| $10^6$ | 8,562 | 0.013085807 | 0.622767516 | 6,380 |
| $10^7$ | 72,435 | 0.012912865 | 0.740164465 | 461,705 |
| $10^8$ | 628,068 | 0.012714835 | 0.837780847 | 34,748,980 |

The crude ratio grows as predicted by the divergence of $\sum_p 1/p$ (it is driven by the crude assumption that *every* shared prime $p$ contributes a full factor $p^{\min(e_1,e_2)}$); the exact 2-generator ratio stays small and slowly decreasing (the excess is produced only on $\lambda$-collisions, whose probability is $\approx1/(p+1)$). This is the quantitative content of the heuristic **HEURISTIC**: excess correlation $\sum_{p>D}O(1/p^2)=O(1/D)$. At $Q=10^8$ the total pair-prime tiles ($1{,}727{,}814{,}814$) vs collisions ($34{,}751{,}547$) show that $\approx 98\%$ of pair-prime tiles have $G_p=1$ (independent rows).

### 3.3 Sensitivity in $D$ at $Q=10^6$

| $D$ | $\lvert S(10^6,D)\rvert$ | $R_{\rm exact}$ | $R_{\rm crude}$ | medium collisions / expected ($z$) |
|---:|---:|---:|---:|---|
| 13 | 10,124 | 0.019941497 | 0.740252484 | $98 / 115.13$ ($-1.60$) |
| 23 | 8,562 | 0.013085807 | 0.622767516 | $76 / 81.62$ ($-0.62$) |
| 47 | 7,245 | 0.003424764 | 0.456574397 | $65 / 66.71$ ($-0.21$) |
| 89 | 6,327 | 0.001340386 | 0.335339651 | $58 / 60.92$ ($-0.37$) |

As $D$ grows the exact ratio drops sharply (from $0.0199$ to $0.00134$; both small and medium collisions track random). The crude ratio drops only moderately with $D$ and rises with $Q$.

---

## 4. What the data say (and do not say)

**NUMERICAL EVIDENCE (exact finite computations).**
1. For every $Q$ tested and every one of the three ranges, the collision counts of $\lambda(q,p)$ are consistent with independent uniform values in $\mathbb{P}^1(\mathbb{F}_p)$. There is no visible algebraic bias in the medium range $(\ln Q)^2<p\le Q^{1/2}$ at these scales.
2. The 2-generator determinant reduces the correlation ratio by a factor $\sim 34$ at $Q=10^5$ and $\sim 66$ at $Q=10^8$ compared to the crude gcd bound; the reduction factor grows with $Q$, as expected.
3. Inactive incidences ($p\mid m_q$ but $p\nmid M_q$) are negligible: $0,10,122$ for $Q\le10^8$.

**What is NOT proved.** None of this bounds the number of colliding pairs for medium $p$ uniformly in $Q$; it is an empirical statement about the range $Q\le10^8$, $D=23$. In particular, it does **not** turn the second-moment heuristic into an unconditional (or even GRH) theorem for $p$ near $Q^{1/2}$.

---

## 5. Exact characterisation of the collision condition

It is useful to record the elementary equivalence used in the literature comparison. For $q\in S(Q,D)$, $p\mid M_q$ and $t\in\mathbb{F}_p$, if $p^e\parallel m_q$ and $e'(q,p)=e$ (the generic case; inactive/defective cases are handled by the reduced logs above), then
$$\lambda(q,p)=t \iff (9\cdot 4^{-t})^{(q-1)/(2p)}\equiv1\pmod q \iff 9/4^t\text{ is a }p\text{-th power in }\mathbb{F}_q^\times.$$
More generally with $p^{e'}=p^{e'(q,p)}$ the same test holds after raising to $m_q/p^{e'}$; the condition is simply that the projection of $9/4^t$ to the $p$-Sylow image is trivial. For $t=\infty$ one tests $4$ instead. Thus a collision between $q_1,q_2$ at $p$ means that $q_1,q_2$ both split (in the appropriate $p$-th power residue condition) in the same one of the $p+1$ Kummer cosets of
$$K_{p,t}:=\mathbb{Q}\bigl(\zeta_p,\ (9/4^t)^{1/p}\bigr),\qquad [K_{p,t}:\mathbb{Q}]\mid p(p-1)$$
(degree $p(p-1)$ unless $9/4^t$ is a rational $p$-th power). In particular, the collision condition is a **degree-$\asymp p^2$ Chebotarev condition** on the prime $q$, with conductor/discriminant $\exp(O(p\log p))$ (ramified only at $p$ and the primes of $9\cdot4^t$, i.e. $2,3$). This is the structural reason the medium range is hard: it asks for splitting in high-degree Kummer extensions with varying modulus $p$ up to $Q^{1/2}$.

---

## 6. Literature search: what is known, and why it does not reach the medium range

We searched for results on pairs of primes colliding in multiplicative orders / Artin-like problems. **No theorem was found that controls the number of colliding pairs $(q_1,q_2)$ at a common prime $p$ uniformly for $(\ln Q)^A < p\le Q^{1/2}$** (nor even, unconditionally, for the small range at the required strength). The closest results and their exact scope:

1. **Hooley (1967), Artin under GRH.** Hooley's proof of Artin's primitive root conjecture (J. Reine Angew. Math. 225, 209–220) splits the "bad" primes $p$ (our $q$) dividing $q-1$ into small, medium and large ranges: small primes handled by GRH-effective Chebotarev for $K_{p,t}$, medium primes by Brun–Titchmarsh/Bombieri–Vinogradov on the *congruence* $q\equiv1\pmod p$ alone, and large primes by elementary bounds on prime divisors of $a^n-1$. For our problem the congruence bound alone is insufficient in the medium range because we also need the $p$-th power residue class $\lambda(q,p)$; and the Kummer extension has degree $\asymp p^2$ rather than $p$.
2. **Hooley's method under GRH — quantitative range on small primes.** For fixed $p,t$, the density of primes $q\equiv3\pmod4$ splitting completely in $K_{p,t}$ is $\asymp 1/(p(p-1))$ (with the D-rough condition adding only a fixed finite-sieve factor for fixed $D$). Effective Chebotarev under GRH gives error $\ll \sqrt Q\log(\text{disc}\,K_{p,t})\cdot(\log Q)^C \ll \sqrt Q\,p(\log Q)^C$. The main term in one class is $\asymp Q/(p^2\log Q)$. Comparing, GRH covers $p\lesssim Q^{1/6}/(\log Q)^B$ for fixed $D$ (and in particular the whole small range $p\le(\ln Q)^A$ for any fixed $A$). It stops far short of $Q^{1/2}$; for $p\sim Q^{1/2}$ the main term per class is $\asymp1/\log Q$, while the error is $\gg\sqrt Q\cdot Q^{1/2}=Q$. **Even GRH-effective Chebotarev leaves the upper part of the medium range open.**
3. **Bombieri–Vinogradov / Linnik / primes in arithmetic progressions.** BV controls $\sum_{p\le Q^{1/2}/(\log Q)^B}|\pi(Q;p,1)-\mathrm{Li}(Q)/\varphi(p)|$ (moduli up to essentially $Q^{1/2}$), and Linnik/GRH bounds the least prime in $q\equiv1\pmod p$. These control *how many* $q$ are $1\bmod p$, not how their $\lambda(q,p)$ values distribute. To bound collisions one would need a distribution theorem for the *joint* condition "$q\equiv1\pmod p$ and $9/4^t$ is a $p$-th power mod $q$" averaged over $p$ and $t$ up to $Q^{1/2}$ — a large-sieve/Kummer-splitting statement not supplied by BV. The standard BV exponent $1/2$ is also exactly the boundary of the medium range, so there is no slack at $p\sim Q^{1/2}$.
4. **Bourgain–Konyagin and sum-product / exponential sums over multiplicative subgroups.** Bourgain–Konyagin (Comptes Rendus Math. 337 (2003), 75–80), Bourgain–Glibichuk–Konyagin (J. London Math. Soc. 73 (2006), 380–398; exposition by Kurlberg, arXiv:0705.4573) give strong exponential-sum cancellation over multiplicative subgroups $H\le\mathbb{F}_p^\times$, and Bourgain–Karagulyan etc. applications to multiplicative orders *inside a fixed $\mathbb{F}_p$*. They do not control the distribution, over varying primes $q\le Q$ with $q\equiv1\pmod p$, of the $p$-th power residue symbol of a fixed rational $9/4^t$; in our problem the varying field is $\mathbb{F}_q$ with degree-$p^2$ extensions, not a subgroup of a fixed $\mathbb{F}_p$.
5. **Pappalardi (1996), order of finitely generated subgroups.** F. Pappalardi, J. Number Theory 57 (1996), 207–222, proves for a rank-$r$ subgroup $\Gamma\le\mathbb{Q}^\times$ that $|\Gamma\bmod p|\ge p^{r/(r+1)}\exp((\log p)^\delta)$ for almost all primes $p$ unconditionally, and under GRH $|\Gamma\bmod p|\ge p/\psi(p)$ for almost all $p$. Applied to $\Gamma=\langle4,9\rangle$ (rank 2), this controls the *size* $M_q$ (it tells us $M_q$ is usually large, consistent with our finding that inactive incidences are $122/1.1\times10^6$), but says nothing about the equality of the *directions* $\lambda(q_1,p),\lambda(q_2,p)$ for two different primes $q_1,q_2$ sharing $p$. Pappalardi's later $r$-rank Artin densities (Math. Comp. 66 (1997), 853–868) and Moree/Perucca–Sgobba index-distribution results are also fixed-modulus or single-prime-in-$\mathbb{F}_q$ statements, not uniform pair-collision bounds over $p\le Q^{1/2}$.
6. **Kurlberg–Pomerance (2005, 2013), lower bounds for a single order.** Kurlberg–Pomerance (Acta Arith. 119 (2005), 305–335) prove $\mathrm{ord}_p(e)>p^{1/2+\gamma}$ for a positive proportion of primes (via Baker–Harman) and (GRH) average order asymptotics (Algebra Number Theory 7 (2013), 981–999). Again these are lower bounds for one order $\mathrm{ord}_q(4),\mathrm{ord}_q(9)$ (equivalently typical size of $M_q$), not correlations of the discrete-log ratio across pairs of primes $q$ with a shared factor $p$ of $q-1$.
7. **Moree's Artin survey and Artin in arithmetic progressions.** Moree, *Artin's primitive root conjecture — a survey*, Integers 12 (2012), 1305–1416 (and Moree 1999/2008 for $q$ in a prescribed arithmetic progression) gives explicit densities under GRH for a fixed modulus. The uniformity in the modulus is only over fixed/bounded moduli; it does not give uniform control when the modulus is the prime $p$ itself varying up to $Q^{1/2}$. Fan–Pollack (arXiv:2505.05601; Mathematika 2025) prove a uniform Hooley asymptotic under GRH when $\log x/\log\log(2|g|)\to\infty$ (and $p_g\ll(\log|g|)^{19}$), which is the kind of uniformity relevant to small primes $p\le(\ln Q)^A$ for fixed $t$, but it concerns one fixed base $g$ and primitive-root indices, not $p^2$ Kummer splitting for all $p,t$ up to $\sqrt Q$ simultaneously.
8. **Maynard.** Targeted searches found no Maynard theorem on colliding multiplicative-order ratios or Artin-type pair correlations; his well-known results concern primes in short intervals / with restricted digits / large prime factors of linear forms, not this Kummer collision problem. We record this as a negative search result rather than stretch an analogy.

**Bottom line of the literature check (honest).** All known unconditional tools either (i) bound prime counts in APs without multiplicative-order content (BV/Brun–Titchmarsh), or (ii) prove single-prime order lower bounds for almost all primes (Pappalardi, Kurlberg–Pomerance, Erdős–Murty), or (iii) give cancellation inside a fixed finite field (Bourgain–Konyagin). None controls the *joint* distribution of $\lambda(q,p)$ over primes $q\le Q$ split by a common prime $p$ in the medium range. Under GRH, effective Chebotarev reaches only $p\lesssim Q^{1/6}/\mathrm{polylog}(Q)$ for these degree-$\asymp p^2$ Kummer fields; the range around $Q^{1/2}$ remains completely out of reach. This matches the warning in `PROOF.md` ("Turning this into an unconditional proof requires uniform control of colliding pairs $(q_1,q_2)$ for medium primes $p$ without GRH") and sharpens it: **even GRH does not fill the upper medium range.**

---

## 7. Relation to $B_k(X) = o_k((\ln X)^k)$ — where the wall is

- **Proved in this session (exact finite computations, not new asymptotic theorems):** the exact 2-generator correlation ratio stays small and slowly decreases up to $Q=10^8$; the crude gcd ratio grows; $\lambda(q,p)$ collisions match the random model in small, medium and large ranges up to $Q=10^8$.
- **Still HEURISTIC:** replacing the actual $S(Q,D)$ primes by the random model to bound the second moment by $o(Q)$ or to conclude $o((\ln X)^2)$. The empirical uniformity at $Q\le10^8$ supports the heuristic strongly but cannot be extrapolated without a theorem.
- **The wall:** for the second-moment route one needs, for some $D$ and all large $Q$,
  $$\sum_{p>D}\frac{\#\{\text{colliding pairs at }p\}}{p^2}\to 0 \quad\text{or at least}\quad \text{uniform control of collisions for }p\in[(\ln Q)^A,Q^{1/2}].$$
  The medium range is exactly where the degree-$p^2$ Kummer fields have discriminant too large for GRH-effective Chebotarev and where BV only sees the congruence $p\mid q-1$. Without a new large-sieve/Kummer-splitting theorem over varying $p$, the route stops at the heuristic. **This is the same wall documented in F7 of `QWEN_NOTES_891.md`; Front E makes the wall quantitatively precise and empirically well-tested, not passable.**

---

## 8. Reproduction and files

All code is zero-dependency; stdlib Python only for the independent verifier.

```bash
cd submissions/erdos-891-smooth-centres
rustc -O -C target-cpu=native frontE_891.rs -o frontE_891

# Q=10^5, 10^6, 10^7, 10^8 (D=23, A=2):
./frontE_891 100000    23 2 scripts/results_frontE_Q1e5.json
./frontE_891 1000000   23 2 scripts/results_frontE_Q1e6.json
./frontE_891 10000000  23 2 scripts/results_frontE_Q1e7.json
./frontE_891 100000000 23 2 scripts/results_frontE_Q1e8.json

# Independent Python verification (recomputes Q=10^5 from scratch with
# direct power-enumeration logs, checks all JSONs and random-model asserts):
python scripts/verify_frontE.py
```

Files:
- `frontE_891.rs` — exact Rust measurement program (sieve, SPF, $p$-Sylow generators, BSGS discrete logs with explicit `g^u=A`, `g^v=B` asserts, local gluing factor, collision and correlation statistics, JSON output). Runtime: $0.01$ s ($10^5$), $0.11$ s ($10^6$), $2.3$ s ($10^7$), $59.4$ s ($10^8$) on the 12-thread machine.
- `scripts/results_frontE_Q1e5.json`, `..._Q1e6.json`, `..._Q1e7.json`, `..._Q1e8.json` — full measured outputs (ranges, expected/variance/z, local $R$'s, top primes, thresholds).
- `scripts/frontE_Q1e5_log.txt`, `..._Q1e6_log.txt`, `..._Q1e7_log.txt`, `..._Q1e8_log.txt`, `scripts/frontE_D_sensitivity_log.txt` — logs.
- `scripts/verify_frontE.py` + `scripts/verify_frontE_log.txt` — independent verifier: recomputes $Q=10^5$ in pure Python using direct discrete-log search (a different algorithm from the Rust BSGS), matches all integer counts and both ratios to $<10^{-10}$, then asserts all $Q=10^6,10^7,10^8$ JSONs have exact internal consistency, $|z|<3.5$ per range, medium ratio within $5\%$ when expected $>100$, and monotone trends $R_{\rm exact}\downarrow$, $R_{\rm crude}\uparrow$. **ALL ASSERTS PASS.**

---

## 9. Auditor notes / weaknesses (read these first)

1. **Finite range only.** All statements about collisions are exact computations for $Q\le10^8$, $D=23$ (plus $D$-sensitivity at $Q=10^6$). No asymptotic claim is proved. The $z$-scores are descriptive: the same pair of primes $q_1,q_2$ can share several primes $p$, so the sum of per-$p$ variances overstates independence and the aggregate $z$ should not be read as a rigorous hypothesis test.
2. **Old crude number `0.4848` vs our `0.485463`.** Our exact $Q=10^5$ reconstruction reproduces `0.014456` (quoted `0.01445`) exactly to quoted digits, but the crude value differs by $0.14\%$. The old script is absent; our definition is written explicitly in §1.2, and the independent Python recomputation matches it. The discrepancy is flagged, not hidden.
3. **Active-image correction $M_q\ne m_q$.** Up to $Q=10^6$ we found $M_q=m_q$ for every $q$, so the old headline is insensitive to this point; at $Q=10^7/10^8$ there are $10/122$ exceptional $q$ and we use the mathematically correct image subgroup $M_q$ (with reduced logs $u',v'$). Both $m$-weight and $M$-weight versions are not separately reported at $10^8$; the verifier independently checks the Rust definition, not a second asymptotic model.
4. **Discrete-log correctness.** BSGS logs are asserted against $g^u=A$, $g^v=B$ inside the Rust run; the independent Python verifier recomputes $Q=10^5$ with direct enumeration. For $Q\ge10^6$, the Rust BSGS is checked by the same internal assertions and by statistical consistency, not by a second full Python implementation (though the verifier checks all JSON arithmetic and range thresholds).
5. **Choice of $A=2$.** The threshold $(\ln Q)^A$ is not intrinsic; we chose $A=2$ so that $(\ln Q)^2<Q^{1/2}$ at all tested heights (at $Q=10^6$, $(\ln Q)^3=2636>1000$). Different $A\in(1,2.6)$ only move the boundary between "small" and "medium" inside the same perfect random-like regime; no qualitative change is expected, but no $A$-scan table is included.
6. **Small-prime threshold vs GRH range.** §6 estimates GRH-effective Chebotarev reaching $p\lesssim Q^{1/6}/\mathrm{polylog}(Q)$; that estimate uses the standard discriminant bound $\log|\mathrm{disc}K_{p,t}|\ll p\log p$ and effective Chebotarev error $\ll\sqrt Q\log(\mathrm{disc}\,K)\cdot(\log Q)^C$ (up to standard constants). The exact $(\log Q)^C$ and the treatment of the D-rough sieve are not optimized; the point is only the exponent gap between $Q^{1/6}$ and $Q^{1/2}$, not a sharp threshold.
7. **Literature is a search-based review**, not a proof of impossibility: absence of a known theorem in the accessed sources is not a theorem that none exists. The specific claims cited (Hooley, Pappalardi, Kurlberg–Pomerance, Bourgain–Konyagin, Moree, Fan–Pollack) were checked against the sources listed in §6; no Maynard result on this collision problem was found.

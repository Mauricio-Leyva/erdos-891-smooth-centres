# Front F — On the unconditional route to $B_2(X)=o((\ln X)^2)$ via Turán–Kubilius/Chebyshev, periodic conditioning and the residual collision sum

*Date: 2026-12-21 (continuation 4, theory only).*
*Status labels: **PROVEN** (unconditional), **PROVEN CONDITIONALLY** (explicit hypothesis stated), **PROVEN PARTIAL** (a lemma, not the global result), **NUMERICAL** / **HEURISTIC** / **OPEN WALL**.*

This note attacks the single question posed for this round: can one bound the residual covariance sum $E(\mathcal P,R)$ *on average* (large sieve, character sums, Heath-Brown/BV, Erdős–Pomerance, double counting in $\mathbb F_r$) so as to make the Chebyshev/Turán–Kubilius second moment close unconditionally, without pointwise Chebotarev? The answer is **no for the global theorem as stated**, but the attempt produces one clean unconditional partial lemma (the $R>\sqrt P$ conditioning trick, §4) that eliminates all $r^2$ and $r_1r_2$ terms and makes $E$ itself $o(\mu^2)$ uniformly in the fixed class. The global proof then dies at a **class-concentration step** (§5), which is an Erdős–Kac-type problem for $\omega(2^{a_0}3^{b_0}\pm1)$ over residue classes modulo $M_{R,P}$, not a routine technicality. We locate every wall quantitatively and record explicit counterexamples to naive formulations.

---

## 0. Verdict in one paragraph

1. **The periodic reduction and Chebyshev implication are correct** after two repairs: (i) the conditioning modulus must include the prime-power parts $r^{\lfloor\log_r P\rfloor}$ for $r\le R$ (or it must depend on $P$); the fixed product $\prod_{r\le R}r$ or $\operatorname{lcm}(1,\dots,R)$ does **not** kill high $r$-powers as $P\to\infty$; (ii) one must track the class $(a_0,b_0)$: the conditional mean $\mu_\pm(C)$ is *not* uniform over classes, and explicit classes have $\mu(C)\to0$.
2. **A genuine unconditional partial lemma exists** (§4): choose $R=R(P)$ with $R^2>P$ (e.g. $R=P/\ln\ln P$) and $M=M_{R,P}=\prod_{r\le R}r^{\lfloor\log_r P\rfloor}$. Then for every $p\le P$ the quotient order $h_p'=h_p/\gcd(h_p,M)=h_p^{>R}$ is either $1$ or a **single prime** $r>R$. Hence local gluing only occurs between two $p$'s having the *same* prime $h_p'=r$ and colliding $\lambda$; there are no $r^e$ ($e\ge2$) and no $r_1r_2$ cross terms, and the crude count of primes in AP gives
   $$E_M\ll\frac{P^2}{R^2\log R}\ll\frac{(\ln\ln P)^2}{\ln P}=o\big((\ln\ln P)^2\big).$$
   This works **without any Chebotarev, large sieve, BV or GRH**, uniformly for every class, and is smaller than the Chebyshev denominator of any class with $\mu_C\ge c\ln\ln P$.
3. **Why this does not prove $M(X)=o((\ln X)^2)$ globally:** to sum the Chebyshev bound over all $M^2$ classes one needs most classes to satisfy $\mu_{\pm,C}\ge c\ln\ln P$. The average over classes does equal $\sum_{p\le P}1/h_p\ge c\ln\ln P$, but concentration fails to be known: explicit classes such as $(a_0,b_0)=(1,0)$ have $\mu_-(C)\le \pi(P)/R=O(\ln\ln P/\ln P)\to0$ (and for $c+1$, the class $(0,0)$ has $\mu_+(C)=0$ exactly while $R\ge2$). Proving that the fraction of classes with small $\mu$ is $o(1)$ has a second moment equal to the original gluing sum for the small-prime parts ($r\le R$), or equivalently requires an Erdős–Kac/Turán–Kubilius theorem for $\omega(2^{a_0}3^{b_0}\pm1)$ on a residue grid of size $M$. No such theorem is known (and `FRONT_A_891.md` §6 already records its absence).
4. **Other average routes fail before the same wall:** fixed-$r$ collision is Chebotarev in the Kummer field $K_{r,t}=\mathbb Q(\zeta_r,(3/2^t)^{1/r})$ of degree $\asymp r^2$ and discriminant $\exp(O(r^2\log r))$. Under GRH effective Chebotarev covers only $r\lesssim P^{1/8}/\mathrm{polylog}\,P$ (this corrects the optimistic $P^{1/6}$ quotation in `FRONT_E_891.md` §6), leaving the whole range $[P^{1/8},P]$ open even under GRH. BV/Brun–Titchmarsh see only $p\equiv1\bmod r$, not the $r$-th power residue class; large sieve for Dirichlet characters does not see varying $\mathbb F_p$ power-residue symbols; Erdős–Pomerance/Pappalardi/Kurlberg–Pomerance control divisors/orders of $p-1$, not collisions of $\lambda$; double counting in $\mathbb F_r$ saturates at the worst-case concentration.
5. **Subfamilies $\mathcal P$:** (i) $\mu(P)\to\infty$ holds for all primes (trivially $\mu_-\ge\sum1/(p-1)\sim\ln\ln P$; for $+1$, the active primes $h_p$ even have positive density by quadratic reciprocity). Excluding finitely many small prime factors of $h_p$ is positive density for fixed $R$ (finite Chebotarev). But no **unconditional** subfamily is known where (i) holds and (ii) follows for *unconditioned* $E$ at fixed small $R$; smooth/prime-valued $h_p$ subfamilies would require unknown infinitude/density results (safe primes, shifted smooth primes, etc.). The only unconditional (i)+(ii)-type statement we can prove is the residual $E_M=o(\mu^2)$ of §4 after the $P$-dependent conditioning; it does not solve the class concentration.

**Net result: no unconditional and no GRH-conditional proof of $M(X)=o((\ln X)^2)$ from this route. We isolate a new clean partial lemma and an explicit remaining hypothesis (H-class) equivalent to the unresolved Erdős–Kac input.** Nothing here changes the main wall of `FRONT_A`/`FRONT_E`.

---

## 1. Exact setup and the periodic reduction

Let
$$\mathcal B_X=\{(a,b)\in\mathbb Z_{\ge1}^2:\ a\ln2+b\ln3\le\ln X\},\qquad N(X)=|\mathcal B_X|=\frac{(\ln X)^2}{2\ln2\ln3}+O(\ln X).$$
For a centre $c=2^a3^b$ put $P=P(X)=\frac12\ln\ln X$ and $\mathcal P_P=\{p\text{ prime}:5\le p\le P\}$. For $p\in\mathcal P_P$ let
$$H_p=\langle2,3\rangle\le(\mathbb Z/p\mathbb Z)^\times,\qquad h_p=|H_p|\mid p-1.$$
Recall $h_p=\operatorname{lcm}(\operatorname{ord}_p(2),\operatorname{ord}_p(3))$ because $H_p$ is cyclic; in particular $2,3$ generate $H_p$ and their orders divide $h_p$.

### Lemma 1 (periodic equidistribution — PROVEN)
Let $L$ be a positive integer multiple of all $h_p$ for $p\le P$ (e.g. $L=\ell_P:=\operatorname{lcm}_{p\in\mathcal P_P}h_p$). For each class $\mathbf r=(a_0,b_0)\in(\mathbb Z/L\mathbb Z)^2$, let $N_{\mathbf r}(X)=\#\{(a,b)\in\mathcal B_X:(a,b)\equiv\mathbf r\bmod L\}$. Then uniformly in $\mathbf r$,
$$N_{\mathbf r}(X)=\frac{N(X)}{L^2}+O\!\left(\frac{\ln X}{L}+1\right).$$
Consequently the total discrepancy over all classes is $O(L\ln X+L^2)$, and if $L\le e^{(1+o(1))P}$ then this is $\le(\ln X)^{1/2+o(1)}\ln X+(\ln X)^{1+o(1)}=o((\ln X)^2)$.

*Proof.* Write $a=a_0+Lu$, $b=b_0+Lv$ with $u,v\ge0$ (adjusting the representative of the class changes the count by $O(1)$). The constraints are
$$u\ln2+v\ln3\le \frac{\ln X-a_0\ln2-b_0\ln3}{L}.$$
The number of lattice points in a right triangle of legs $A=\ln X/(L\ln2)+O(1)$, $B=\ln X/(L\ln3)+O(1)$ is its area $\frac12AB$ plus the usual boundary term $O(A+B+1)$:
$$\frac{(\ln X)^2}{2L^2\ln2\ln3}+O\!\left(\frac{\ln X}{L}+1\right)=\frac{N(X)}{L^2}+O\!\left(\frac{\ln X}{L}+1\right).\qquad\square$$

Since $h_p\le p-1\le P$ for $p\le P$, $\ell_P\mid\operatorname{lcm}(1,\dots,P)=e^{P+o(P)}$. With $P=\frac12\ln\ln X$,
$$\ell_P\le e^{(1/2+o(1))\ln\ln X}=(\ln X)^{1/2+o(1)},$$
so $\ell_P\ln X=o((\ln X)^2)$ and $\ell_P^2=o((\ln X)^2)$. This matches the prompt's $O(\ell_P\ln X)$.

### Exact uniformity modulo $p$ (PROVEN)
For fixed $p\in\mathcal P_P$, the map $(a,b)\bmod\ell_P\mapsto 2^a3^b\bmod p$ is a surjective homomorphism onto $H_p$ (because $2,3$ generate $H_p$ and $h_p\mid\ell_P$), hence uniform on $H_p$. Therefore, over a random class modulo $\ell_P$,
$$\mathbb P(p\mid c-1)=\frac1{h_p},\qquad
\mathbb P(p\mid c+1)=\frac{\mathbf 1_{-1\in H_p}}{h_p}.$$
Since $H_p$ is cyclic, $-1\in H_p\iff 2\mid h_p$. For the $+$ sign the active primes are those with $h_p$ even; they have positive density (e.g. any prime $p\equiv3\bmod4$ with at least one of $2,3$ a non-square has $h_p$ even; quadratic reciprocity gives a positive proportion of such primes in residue classes mod $24$), hence
$$\mu_0^-(P):=\sum_{p\le P}\frac1{h_p}\ge\sum_{p\le P}\frac1{p-1}\sim\ln\ln P,$$
and $\mu_0^+(P):=\sum_{p\le P,\,2\mid h_p}1/h_p\ge c\ln\ln P$ as well. So the *unconditioned* first moments diverge for both signs.

---

## 2. Conditioning: what really disappears, and why the class matters

The prompt suggests fixing $R\ge1$, $M_R=\prod_{r\le R}r$ (or $\operatorname{lcm}(1,\dots,R)$), and a class $(a,b)\equiv(a_0,b_0)\bmod M_R$, claiming that the new generators $2^{M_R},3^{M_R}$ kill all correlations from primes $r\le R$. Two corrections are necessary.

### 2.1 The modulus must carry the $r$-power parts of $h_p$ (correction)
Let $h_p=\prod_r r^{v_r(h_p)}$. To kill the $r$-Sylow part of $H_p$ by raising to $M$, one needs $v_r(M)\ge v_r(h_p)$. Since $h_p\le p-1\le P$, one has $v_r(h_p)\le\lfloor\log_r P\rfloor$. Define
$$M_{R,P}:=\prod_{\substack{r\le R\\r\ \mathrm{prime}}} r^{\lfloor\log_r P\rfloor}.$$
Then $h_p^{>R}:=\prod_{r>R}r^{v_r(h_p)}$ satisfies
$$\gcd(h_p,M_{R,P})=h_p^{\le R}:=\prod_{r\le R}r^{v_r(h_p)},\qquad
|\langle2^{M_{R,P}},3^{M_{R,P}}\rangle\bmod p|=\frac{h_p}{\gcd(h_p,M_{R,P})}=h_p^{>R}.$$
Also $M_{R,P}\mid\operatorname{lcm}(1,\dots,P)$.

If instead one takes $M_R=\prod_{r\le R}r$ (only $v_r=1$) or $\operatorname{lcm}(1,\dots,R)$ ($v_r=\lfloor\log_r R\rfloor$), then for fixed $R$ and $P\to\infty$ there are primes $p\le P$ with $v_r(h_p)>v_r(M_R)$ (e.g. $p\equiv1\bmod r^{e}$ and $r\mid\operatorname{ord}_p(2)$ for arbitrarily large $e$); the residual quotient order still contains $r^{v_r(h_p)-v_r(M_R)}$. The claim "all correlations from $r\le R$ disappear" is therefore false for fixed $M_R$; the $r$-Sylow collisions at $r\le R$ persist at higher exponent. The correct fixed-$R$ object is $h_p^{>R}$ with $M=M_{R,P}$, or one must replace $M_R$ by $M_{R,P}$. Notice that for fixed $R$ the size is still harmless:
$$\log M_{R,P}\le \pi(R)\log P=O_R(\log P)=o(P),$$
so $L=\operatorname{lcm}(\ell_P,M_{R,P})\mid\operatorname{lcm}(1,\dots,P)$ still satisfies $L\le e^{P+o(P)}$ and the boundary error remains $o((\ln X)^2)$. Thus the $P$-dependence of $M_{R,P}$ does **not** break the periodic reduction.

### 2.2 The conditional law in a fixed class
Fix a class $C=(a_0,b_0)\bmod M$ with $h_p^{\le}:=\gcd(h_p,M)$ and $h_p':=h_p/h_p^{\le}$. Put $c_0=2^{a_0}3^{b_0}$ and $K_p=\langle2^M,3^M\rangle\bmod p$, a cyclic subgroup of $H_p$ of order $h_p'$. For $a=a_0+MA$, $b=b_0+MB$,
$$c\equiv c_0\,(2^M)^A(3^M)^B\pmod p,$$
and $(A,B)$ is equidistributed modulo $\ell_P'=\operatorname{lcm}_{p\le P}h_p'$ (one checks $L/M=\ell_P^{>R}$ when $M=M_{R,P}$; for general $M$ use $L=\operatorname{lcm}(\ell_P,M)$). Hence the conditional probabilities are
$$\mathbb P_C(p\mid c-1)=\begin{cases}1/h_p',&c_0\in K_p,\\0,&c_0\notin K_p,\end{cases}
\qquad
\mathbb P_C(p\mid c+1)=\begin{cases}1/h_p',&-c_0^{-1}\in K_p,\\0,&-c_0^{-1}\notin K_p.\end{cases}$$
Define the conditional mean
$$\mu_{\pm,C}(P):=\sum_{p\le P}\frac{\mathbf 1_{\{\pm\text{-membership at }p\}}}{h_p'}.$$
Two concrete class phenomena (important for the audit):

* **The class $(0,0)$ for the minus sign.** $c_0=1\in K_p$ for every $p$, so $\mu_{-,C}=\sum_{p\le P}1/h_p'\ge\sum_{p\le P}1/h_p\ge c\ln\ln P$ always. In fact, for $M=M_{R,P}$ and $P$ large, $h_5,h_7,h_{11}\mid M$ (their prime factors are $\le R$ and powers $\le P$), so every centre in this class satisfies $c\equiv1\pmod{5\cdot7\cdot11}$; hence $M(X)$ has **zero** centres in this class. This is a strong deterministic exclusion, not a probabilistic estimate.
* **The class $(1,0)$ for the minus sign at large $R$.** Here $c_0=2$. For every $p$ with $h_p'=1$ we have $K_p=\{1\}$ and $2\notin K_p$ ($p\ge5$), so these primes contribute $0$. For the remaining $p$, $h_p'>1$ contributes at most $1/h_p'\le1/R$, and there are at most $\pi(P)$ of them:
  $$\mu_{-,C}(P)\le\frac{\pi(P)}{R}=O\!\left(\frac{\ln\ln P}{\ln P}\right)\to0$$
  for $R=P/\ln\ln P$. Thus $\mu_{\pm,C}\to\infty$ is **false for every fixed class**; it fails already for $(1,0)$ (and for every fixed $(a_0,b_0)$ with $c_0-1$ having at most two prime divisors, $\mu_{-,C}$ stays bounded by $2+o(1)$).
* **The class $(0,0)$ for the plus sign.** If $R\ge2$, then $M$ is even and contains $2^{\lfloor\log_2P\rfloor}$, so $h_p'$ is odd for all $p\le P$; $K_p$ has odd order and cannot contain $-1$ (order $2$). For $c_0=1$ the membership condition $-c_0^{-1}\in K_p$ is $-1\in K_p$, false for all $p$; hence $\mu_{+,C}=0$ and no prime $p\le P$ divides $c+1$ anywhere in this class. (The class has only $N(X)/M^2=o(N(X))$ centres since $M\to\infty$, so this alone is harmless, but it shows that one cannot assert a uniform positive mean for the $+$ sign in a fixed class when $2\mid M$.)

Averaging $\mu_{\pm,C}$ over all classes mod $M$ repairs the mean:
$$\frac1{M^2}\sum_{C\bmod M}\mu_{\pm,C}(P)=\sum_{p\le P}\frac1{h_p}\quad(\text{for }+ \text{ restricted to }h_p\text{ even}),$$
because $c_0$ is uniform in $H_p/K_p$ of order $h_p^{\le}$ and membership holds for fraction $1/h_p^{\le}$. So the mean is $\ge c\ln\ln P$, but this is only an average over exponentially many classes; it does not give a lower bound for a typical or all class, and §5 shows why the lower tail is the real obstruction.

### 2.3 Chebyshev lemma and exact second moment (PROVEN)
Within a class $C$, let $Z_{\pm}(A,B)=\sum_{p\le P}\mathbf 1_{p\mid c\pm1}$. For distinct $p,q$, let $G_M(p,q)$ be the index of the image of $\mathbb Z^2\to K_p\times K_q$ in the product:
$$G_M(p,q)=\frac{h_p'h_q'}{|\{( (2^M)^{u}(3^M)^{v}\bmod p,\ (2^M)^{u}(3^M)^{v}\bmod q):(u,v)\in\mathbb Z^2\}|}.$$
Then for every event pair in the image the joint probability is $G_M/(h_p'h_q')$; if the target pair is not in the image the joint probability is $0$ and the covariance is negative. Hence, using $\operatorname{Var}(\mathbf 1_{p})=P_p(1-P_p)\le P_p$ and bounding negative covariances by $0$,
$$\operatorname{Var}_C(Z_\pm)\le \mu_{\pm,C}(P)+E_M(P),\qquad
E_M(P):=\sum_{\substack{p\ne q\le P\\ p,q\ \mathrm{primes}}}\frac{G_M(p,q)-1}{h_p'h_q'}. \tag{2.1}$$
If $\mu_{\pm,C}>2$ and $E_M=o(\mu_{\pm,C}^2)$, Chebyshev gives, up to the periodic $o(N)$ error of Lemma 1,
$$\frac{\#\{(a,b)\in\mathcal B_X:(a,b)\equiv C\bmod M,\ \omega(c\pm1)\le2\}}{N_C(X)}
\le \frac{\operatorname{Var}_C(Z_\pm)}{(\mu_{\pm,C}-2)^2}
\le \frac{\mu_{\pm,C}+E_M}{(\mu_{\pm,C}-2)^2}. \tag{2.2}$$
If $\mu_{\pm,C}\ge c\ln\ln P$ and $E_M=o((\ln\ln P)^2)$, the RHS is $o(1)$. **Thus the entire question is:** (I) find a uniform bound $E_M(P)=o((\ln\ln P)^2)$ (or per class), and (II) control the fraction of classes with $\mu_{\pm,C}<c\ln\ln P$ (or prove a global second moment without conditioning).

---

## 3. What happens in the local factor: $r^e$, $r_1r_2$, proper divisors $h_p'$

For a pair $p,q$ and a prime $r$, write $e_p=v_r(h_p')\ge0$, $e_q=v_r(h_q')$. Let $g_r$ be a generator of the $r$-Sylow of $K_p$ and $c$ a generator for $K_q$, write the projections of $2^M,3^M$ as powers $r^{e_p}$-th roots:
$$\pi_{p,r}(2^M)=g_r^{\alpha_p},\ \pi_{p,r}(3^M)=g_r^{\beta_p}\pmod{r^{e_p}}\quad(\alpha_p,\beta_p\not\equiv(0,0)\bmod r),$$
and analogously $\alpha_q,\beta_q$. The local factor at $r$ in $G_M(p,q)$ is $r^{\kappa_r}$ with
$$\kappa_r=\min\Big(v_r(\alpha_p\beta_q-\beta_p\alpha_q),\ e_p+v_r(\alpha_q),\ e_q+v_r(\alpha_p),\ e_p+v_r(\beta_q),\ e_q+v_r(\beta_p),\ e_p+e_q\Big). \tag{3.1}$$
(This is the cokernel of the $2\times2$ matrix map $\mathbb Z^2\to\mathbb Z/r^{e_p}\times\mathbb Z/r^{e_q}$; for $e_p=e_q=1$ it is $\kappa_r=1$ iff the rows become proportional mod $r$, i.e. iff $\lambda(p,r)=\lambda(q,r)\in\mathbb P^1(\mathbb F_r)$, and $0$ otherwise.)

Consequences relevant to the prompt's warnings:

* **Higher powers $r^e$.** If $e_p,e_q$ can be large (when the conditioning modulus does not contain the full $r$-power), $g_r$ can be as large as $r^{\min(e_p,e_q)}$; a bound $g_r\le r$ is false. In the worst case the local excess is not $O(1/r)$ but up to $r^{\min(e_p,e_q)}-1$ relative to weights $1/(r^{e_p}r^{e_q})$, which summed over $e_p,e_q$ behaves geometrically like $\sum_{e\ge1}r^{-e}\asymp1/r$ — the same $1/r$ divergence as the squarefree $r$-case, not better. In §4 we make $e_p\in\{0,1\}$ for all $r>R$ by choosing $R>\sqrt P$, which removes this issue completely.
* **Cross terms $r_1r_2$.** In general $G_M(p,q)=\prod_{r\mid\gcd(h_p',h_q')}g_r$ and $G_M-1$ expands into products over several shared primes; a bound of the form $\sum_r$ completely misses pairs sharing two or more primes. The product can be as large as $\gcd(h_p',h_q')$. When $R>\sqrt P$, all residual $h_p'\le P$ have at most one prime factor $>R$, so $\gcd(h_p',h_q')$ is $1$ or a single prime and **all cross terms vanish**.
* **Proper divisors $h_p'\ne p-1$.** The weights are $1/h_p'$ and the local exponent is $v_r(h_p')$, not $v_r(p-1)$; the identity $G_M=\gcd(h_p',h_q')$ is only a worst-case upper bound, equality fails whenever the two generator logs align (which is exactly the $\lambda$-collision). In particular $h_p'=1$ has $K_p=\{1\}$: it contributes covariogram $0$ (no randomness), not $1/h_p'=1$; a deterministic class contributes to $\mu$ only if its target lies in $K_p$.

---

## 4. The clean unconditional partial lemma: $R>\sqrt P$ kills $E_M$

**Lemma 2 (PROVEN, unconditional).** Let $R=R(P)$ satisfy $R^2>P$ (for $P$ large), and choose $M=M_{R,P}$ as in §2. Then for every $p\le P$,
$$h_p'=h_p^{>R}\in\{1\}\cup\{\ell\text{ prime}:\ell>R\}.$$
If $h_p'=h_q'=r>R$ is the same prime, then $K_p\cong K_q\cong\mathbb Z/r$, and
$$G_M(p,q)=\begin{cases}r,&\lambda(p,r)=\lambda(q,r)\in\mathbb P^1(\mathbb F_r),\\1,&\text{otherwise},\end{cases}$$
where $\lambda(p,r)=[\alpha_p:\beta_p]$ are the $\mathbb F_r$-projective logs of the projections of $2$ and $3$ in the $r$-Sylow of $H_p$ (raising to $M$ is an automorphism on the $r$-Sylow). In all other cases ($h_p'=1$ or $h_q'=1$ or distinct residual primes) $G_M(p,q)=1$. Consequently
$$E_M(P)\le \sum_{\substack{r>R\\r\ \mathrm{prime}}}\frac{r-1}{r^2}\binom{n_r}{2}
\le \frac12\sum_{\substack{r>R\\r\ \mathrm{prime}}}\frac{n_r^2}{r}, \qquad n_r:=\#\{p\le P:h_p'=r\}. \tag{4.1}$$

*Proof.* The residual $h_p'$ divides $h_p\le P$ and has no prime factor $\le R$; if it had two prime factors (with multiplicity) both $>R$, their product would exceed $R^2>P$, impossible. Thus $h_p'$ is $1$ or a prime $r>R$. $K_p$ is cyclic of order $h_p'$ and generated by $2^M,3^M$; for $h_p'=1$ it is trivial. For distinct primes $r_1\ne r_2$ the map $\mathbb Z^2\to K_p\times K_q=\mathbb Z/r_1\times\mathbb Z/r_2$ is surjective because each row is primitive modulo its own prime and the primes differ (cokernel order divides the gcd of the $2\times2$ minors; it is invertible mod $r_1$ using the first row and invertible mod $r_2$ using the second). For $h_p'=h_q'=r$, both rows $(\alpha_p,\beta_p),(\alpha_q,\beta_q)\in\mathbb F_r^2\setminus\{0\}$; the cokernel of the $2\times2$ matrix over $\mathbb F_r$ is $\mathbb Z/r$ when the rows are proportional (i.e. $\lambda$ coincide) and trivial otherwise. Finally $n_r\le\pi(P;r,1)$ because $r\mid h_p\mid p-1$; and the pair count with $h_p'=h_q'=r$ is at most $\binom{n_r}{2}$, each contributing $(r-1)/r^2$, giving (4.1). $\square$

**Range estimate.** Since $n_r\le P/r$ (primes $p\equiv1\bmod r$ are among $1+kr$, $1\le k\le P/r$), and by the prime number theorem
$$\sum_{\substack{r>R\\r\ \mathrm{prime}}}\frac1{r^3}\ll\frac1{R^2\log R}\quad(R\ge3),$$
we get from (4.1)
$$E_M(P)\ll \frac{P^2}{R^2\log R}. \tag{4.2}$$
Taking $R=\lfloor P/\ln\ln P\rfloor$ (for $P$ large, $R^2>P$ and $\ln R=(1+o(1))\ln P$):
$$E_M(P)\ll\frac{(\ln\ln P)^2}{\ln P}=o\big((\ln\ln P)^2\big), \tag{4.3}$$
while
$$\log M_{R,P}\le \pi(R)\log P=O\!\left(\frac{P}{\ln\ln P}\right)=o(P),$$
so $M_{R,P}\mid\operatorname{lcm}(1,\dots,P)$ and the periodic boundary error is still $o((\ln X)^2)$.

**Interpretation.** Lemma 2 answers the *average-$E$* part of the question affirmatively in the cleanest possible way: at the cost of choosing $R$ extremely close to $P$ (but still $R=o(P)$ in the sense $R=P/\ln\ln P$, so $M=e^{o(P)}$ and the class decomposition stays finer than the period), the entire collision problem for $r>R$ is eliminated by pure counting of primes in APs. No Chebotarev, no large sieve, no character sums are needed. In particular the $r^2$, $r_1r_2$, and proper-divisor pathologies do not occur in this range.

For any class $C$ with $\mu_{\pm,C}\ge c\ln\ln P$, (2.2) and (4.3) give the **conditional-on-class** bound
$$\frac{\#\{\text{bad in }C\}}{N_C(X)}\le \frac{\mu_{\pm,C}+O((\ln\ln P)^2/\ln P)}{(\mu_{\pm,C}-2)^2}=O\!\left(\frac1{\ln\ln P}+\frac1{\ln P}\right)\to0. \tag{4.4}$$
This is a genuine unconditional theorem for each fixed high-mean class (e.g. the minus class $(0,0)$ is in fact empty for a trivial reason).

---

## 5. Where the global proof dies: class-concentration / Erdős–Kac wall

To deduce $M_\pm(X)=o(N(X))$ from (4.4) one must sum over all $M^2$ classes:
$$\frac{M_\pm(X)}{N(X)}\le \frac{\#\{C\bmod M:\mu_{\pm,C}>c\ln\ln P\}}{M^2}\cdot O\!\left(\frac1{\ln\ln P}\right)
+\frac{\#\{C:\mu_{\pm,C}\le c\ln\ln P\}}{M^2}. \tag{5.1}$$
The first term is harmless if the good classes have the stated mean; the second term is the **class-concentration problem**. It is not a formality:

* We have explicit classes with $\mu_{\pm,C}\to0$ or bounded (e.g. $(1,0)$ for $-$, $(0,0)$ for $+$ with $2\mid M$; any fixed $(a_0,b_0)$ with $2^{a_0}3^{b_0}-1$ having $\le2$ prime divisors $\ge5$ has $\mu_{-,C}$ bounded, because $h_p'\ne1$ primes contribute $O(\pi(P)/R)\to0$ while $h_p'=1$ primes are the fixed prime divisors of $c_0-1$). Individual classes are negligible ($N/M^2=o(N)$), but there are $M^2=e^{o(P)}=\exp(o(\ln\ln X))$ classes.
* The **average** over classes is $\ge c\ln\ln P$ for both signs, but the **second moment over classes** is controlled by
  $$\sum_{p\ne q\le P}\frac{g_{\le}(p,q)-1}{h_p h_q}, \tag{5.2}$$
  where $g_{\le}(p,q)$ is the gluing factor of the quotients $H_p/K_p$ of orders $h_p^{\le R}$ (equivalently, the gluing factor for the small-prime parts of $h_p,h_q$). Indeed, for uniform class $C$, $X_p(C)=\mathbf 1_{c_0\in K_p}/h_p'$ has mean $1/h_p$ and covariance $(g_{\le}(p,q)-1)/(h_p h_q)$. This is precisely the same 2-generator collision sum as the original one, now over the primes $r\le R$ (the primes we conditioned away!), with weights $h_p$ rather than $h_p'$. Conditioning does not remove the hard correlations from the class-averaging step.
* Equivalently, classes with $\mu_{-,C}<c\ln\ln P$ are those for which $c_0-1=2^{a_0}3^{b_0}-1$ has fewer than $c\ln\ln P$ prime divisors in the set $S=\{p\le P:h_p\mid M\}$ (the $R$-smooth $h_p$; the $h_p'>1$ primes contribute only $O(\pi(P)/R)=o(1)$), with $0\le a_0,b_0<M$. Bounding the proportion of such classes is a Turán–Kubilius/Erdős–Kac lower-tail theorem for $\omega(2^{a_0}3^{b_0}-1)$ over a full two-dimensional grid of exponents modulo $M$, and equally for $2^{a_0}3^{b_0}+1$. Such a theorem is not known (the mean-$\omega$ normality and lower-tail results in `FRONT_A_891.md` are numerical at $X\le10^{18}$; §6 of `FRONT_A` explicitly records that no Erdős–Kac theorem exists for these sequences). The same obstruction occurs if one tries to avoid conditioning by averaging $\mu$ over classes.
* Can one use a Chernoff/Markov bound on the number of classes with small $\mu$ from the first moment alone? No: a nonnegative random variable with mean $\sim\ln\ln P$ can be concentrated near $0$ on most classes and huge on a few. The natural Paley–Zygmund lower tail needs the second moment (5.2), i.e. the same collision control. A Selberg-sieve upper bound for classes avoiding/seeing few primes would also need the joint divisibility densities on $c_0$, again (5.2).
* Under additional hypotheses such as a GRH-conditional equidistribution of the $\lambda(p,r)$ for $r\le R$ one could try to show $g_{\le}$ has small average, but R here is $P/\ln\ln P$; even the GRH range in §6 is far below this. We do not have a plausible unconditional route to the class lower tail.

**Hypothesis (H-class) — the precise missing input.** For $R=R(P)$ with $P^{1/2}<R<P$ (e.g. $P/\ln\ln P$) and $M=M_{R,P}$, suppose for both signs $\sigma=\pm1$ and some fixed $c>0$ (or any threshold $\to\infty$ in place of $c\ln\ln P$),
$$\frac{\#\{C\in(\mathbb Z/M)^2:\ \mu_{\sigma,C}(P)<c\ln\ln P\}}{M^2}\longrightarrow0\qquad(P\to\infty). \tag{H}$$
Then Lemma 2 + (5.1)+(4.4) yield **unconditionally** $M(X),M_{+1}(X)=o((\ln X)^2)$ and hence $B_2(X)=o((\ln X)^2)$ via Lemma A1/Corollary A1b. With the quantitative rate $E_M/ \mu^2=O(1/\ln P)$ and Chebyshev rate $O(1/\ln\ln P)$, the loss is $O(1/\ln\ln P)=O(1/\ln\ln\ln X)$ (the user's requested $1/\ln\ln\ln X$ scale). We do not know (H) for either sign; proving (H) for the minus sign is already an Erdős–Kac lower-tail theorem for $\omega(2^{a_0}3^{b_0}-1)$ over a grid of size huge compared with $P$ (though small compared with $P$? $M=e^{o(P)}$); it is not a consequence of GRH or standard sieve methods.

**Audit note:** (H) is not the same as the original $(S_{-1})$; it is a statement about *class residues* $a_0,b_0$ modulo a huge but $o(\ln X)$ modulus, with $P$-dependent $R$. It may be attackable in the future by a different method, but it is not proved here. Without (H), the reduction only gives a lower bound on the mean, not the desired density.

---

## 6. The other proposed routes, and exact points of failure

### 6.1 Pointwise Chebotarev / GRH (and correction of the $P^{1/6}$ estimate)
For a fixed prime $r$ and $t\in\mathbb F_r$, with $e_p=1$ generic, the condition $\lambda(p,r)=t$ is
$$\left(\frac3{2^t}\right)^{(p-1)/r}\equiv1\pmod p,\qquad p\equiv1\pmod r,$$
which means $p$ splits completely in the Kummer field $K_{r,t}=\mathbb Q(\zeta_r,(3/2^t)^{1/r})$ (for $t=\infty$ replace $3/2^t$ by $2$; the condition that $r\mid h_p$ is equivalent to at least one of $2,3$ being a non-$r$-th power, a union/difference of such splitting conditions). The degree is $[K_{r,t}:\mathbb Q]\le r(r-1)$ (usually equal), and its discriminant satisfies
$$\log|\operatorname{disc}K_{r,t}|\ll r^2\log r. \tag{6.1}$$
(The cyclotomic factor has discriminant $r^{r-2}$; raising to $[K:\mathbb Q(\zeta_r)]=r$ contributes $\log \asymp r^2\log r$; the relative Kummer discriminant contributes $O(r^2\log r)$ as well.) Under GRH, effective Chebotarev (Lagarias–Odlyzko) gives an error $\ll\sqrt P(\log P+\log|\operatorname{disc}K|)\ll\sqrt P\,r^2\log(P r)$ against the main term $\operatorname{Li}(P)/(r(r-1))\asymp P/(r^2\log P)$ per class. The main term dominates only when
$$\frac{P}{r^2\log P}\gg \sqrt P\,r^2\log(P r)
\quad\Longleftrightarrow\quad
r^4\ll\frac{\sqrt P}{(\log P)^2\log r},$$
i.e. $r\lesssim P^{1/8}/(\log P)^{3/4}$ (up to powers of $\log\log P$). **This corrects the estimate $Q^{1/6}$ (here $P^{1/6}$) quoted in `FRONT_E_891.md` §6, which implicitly used $\log|\operatorname{disc}|\asymp r\log r$ instead of $r^2\log r$; the wall is even stronger than stated there.** Unconditionally, effective Chebotarev for these fields of growing degree has no uniform range beyond $r$ polylogarithmic in $P$ (zero-free regions for Dedekind zeta functions degrade with degree/discriminant); fixed-$r$ asymptotics exist but are not uniform in $r$. In any case GRH leaves the entire interval $[P^{1/8},P/\ln\ln P]$ untouched, and the crude bound of §4 only takes over for $R>P/\ln\ln P$; the gap is enormous.

Moreover even for fixed $r$ the weighted sums $\sum_{p\le P}1/h_p$ over splitting primes are not just prime counts: one needs the distribution of $|H_p|$; Pappalardi (1996) gives $h_p\ge p^{2/3}e^{(\log p)^\delta}$ for almost all $p$ unconditionally and $h_p\ge p/\psi(p)$ under GRH for almost all $p$, but these are global-order lower bounds, not joint distributions of $\lambda(p,r)$. Under GRH one could try to combine them with effective Chebotarev, but the resulting uniformity still cannot cross $r$ around $P^{1/8}$ and needs an average over $r$ (a large sieve over Kummer extensions) that is not available.

### 6.2 Bombieri–Vinogradov / Heath-Brown / Linnik / Fan–Pollack
* BV controls errors for primes $p\equiv1\bmod r$ averaged over $r\le P^{1/2}/(\log P)^B$. Our collision condition is not merely $p\equiv1\bmod r$; it is the additional $r$-th power residue condition of fixed rational $3/2^t$. BV (even EH) says nothing about this non-abelian Kummer condition; using BV on the congruence alone leaves the worst-case concentration in one $\lambda$-class untouched.
* Heath-Brown-type results (and Hooley's tail) control large prime divisors of $p-1$ or primitive-root/order events; they do not control the projective discrete-log direction $\lambda(p,r)$. Moreover for a large $r>P^{1/2}$ the collision condition involves two different primes $p_1,p_2$ and an unknown $t\in\mathbb F_r$; the Artin-tail trick (bounding primes dividing $2^k-1$ for small $k$) does not apply because $t k$ can be as large as $P$, so the numerator $3^k-2^{tk}$ has no useful small exponent bound.
* Fan–Pollack (2025) give a uniform Artin–Hooley asymptotic under GRH when $\log x/\log\log(2|g|)\to\infty$, with $p_g\ll(\log|g|)^{19}$; this is a strong uniformity statement for primitive roots of a varying rational $g$, but our condition is splitting in the $r^2$-degree Kummer field attached to $3/2^t$ with $t$ ranging over $r$ classes; the uniform range in $\log P$ corresponds again to $r$ much smaller than $P/\ln\ln P$ (already $r\lesssim P^{o(1)}$ for their $x$ threshold), not the needed medium/large range, and the discriminant dependence in (6.1) is worse.

### 6.3 Bourgain–Konyagin and additive-combinatorics estimates over subgroups
Bourgain–Konyagin, Bourgain–Glibichuk–Konyagin, and subsequent sum-product/exponential-sum bounds control characters sums over a multiplicative subgroup $H\le\mathbb F_p^\times$ for a **fixed** prime field $\mathbb F_p$ (uniformity in $p$, not in a family of extensions of degree $r^2$). Our collision is a condition on the $r$-th power residue symbol of a fixed rational modulo two different primes $p_1,p_2$; the finite field and the character both vary with $p$, and the $r$-Sylow subgroup of $H_p$ is not a subgroup of a fixed $\mathbb F_p$ over which one can apply those exponential sum bounds. No transfer theorem from Bourgain–Konyagin to this average over primes and Kummer directions is known.

### 6.4 Erdős–Pomerance and divisor/order results
Erdős–Pomerance (and Pappalardi's applications) bound the scarcity of primes $p\le P$ for which $p-1$ has a divisor in $[y,y\exp((\log y)^\tau)]$ ($\tau\approx0.15$). They control divisors of $p-1$, not divisors of $h_p=|H_p|$ (which may be a proper divisor of $p-1$), and give no information on the discrete logs $\alpha_p,\beta_p$ or the collision $\lambda(p_1,r)=\lambda(p_2,r)$. Pappalardi's $r$-rank Artin density formulas (under GRH) and Kurlberg–Pomerance's single-order bounds concern one prime at a time; they cannot bound pair collisions across two primes $p_1,p_2$ for a shared $r$.

### 6.5 Double counting in $\mathbb F_r$
For fixed $r$, there are $r+1$ projective classes and $n_r$ primes $p$ with $r\mid h_p'$; each prime chooses one class. The trivial double counting
$$\sum_{t\in\mathbb P^1(\mathbb F_r)}n_{r,t}^2\le\left(\sum_t n_{r,t}\right)^2=n_r^2$$
is attained when all $n_r$ primes lie in one class; no purely combinatorial identity in $\mathbb F_r$ improves it. Any improvement requires an arithmetic upper bound on the largest fibre (i.e. Chebotarev/large-sieve information on power-residue symbols), which is exactly the missing ingredient of §6.1–6.3. The same issue appears for the pair weights: no second-moment inequality over the projective line alone can beat the worst-case concentration.

### 6.6 Higher powers and cross terms (summary)
The conditioning $M_{R,P}$ with $R=P/\ln\ln P$ eliminates both pathologies (§4). At any fixed $R\ll P$, they are live: (3.1) allows $g_r$ up to $r^{\min(e_p,e_q)}$; products over $r_1r_2$ can be as large as $\gcd(h_p',h_q')$; and the crude bound leads to the divergent sum
$$\sum_{\substack{r>R}} \frac{1}{r}\quad(\text{over primes})$$
times $\mu_0(P)^2$, i.e. $\mu_0^2(\ln\ln P-\ln\ln R)$, which cannot be $o(\mu_0^2)$ without using cancellation beyond the worst-case coupling. This is the quantitative form of the "naive gcd bound diverges" statement in `PROOF.md`.

---

## 7. Subfamily $\mathcal P$: what can and cannot be proved

Let $\mathcal P\subseteq\mathcal P_P$ be an infinite subfamily (as $P\to\infty$).

* **$\mathcal P=$ all primes.** (i) holds: $\mu_-(P)\ge\sum_{p\le P}1/(p-1)\sim\ln\ln P$. For $+$, active primes are $\{p:h_p\text{ even}\}$, which have positive density: any $p\equiv3\pmod4$ with $(2/p)=-1$ or $(3/p)=-1$ has even order for that generator, hence $h_p$ even; quadratic reciprocity and Dirichlet's theorem give a positive proportion in the classes mod $24$ where this happens, so $\mu_+(P)\ge c\ln\ln P$. But (ii) is exactly the open collision problem for all $r$ at fixed $R$; Lemma 2 only helps after $P$-dependent conditioning.
* **Excluding finitely many small primes $r\le R_0$ from $h_p$ (for fixed $R_0$).** For each prime $r\le R_0$, the set of primes $p$ with $r\mid h_p$ is (up to the congruence $p\equiv1\bmod r$) the condition that at least one of $2,3$ is not an $r$-th power mod $p$, which is a finite Chebotarev condition (for fixed $r$); its complement ($r\nmid h_p$) contains a positive density set of primes (e.g. all $p\not\equiv1\bmod r$, density $1-1/(r-1)$, plus a positive density of $p\equiv1\bmod r$ where both are $r$-th powers). Intersecting finitely many and excluding finitely many primes still leaves a set of positive density (finite Chebotarev in the compositum of fixed fields; or simply restrict to congruence classes avoiding $p\equiv1\bmod r$ for odd $r$, and handle $2$ separately as above). Hence (i) remains true for such subfamilies. But (ii) does not follow: residual primes $r>R_0$ still require collision control, and taking $R_0$ growing with $P$ is not covered by finite Chebotarev.
* **Smooth $h_p$ / $p-1$ $y$-smooth with fixed $y$.** For fixed $y$, the existence of infinitely many primes $p$ with $h_p$ $y$-smooth is not known (it would be an Artin/order-type statement; for $y=2$ it asks for primes with both orders of $2,3$ powers of $2$; for $p-1$ $y$-smooth it includes the open Fermat-prime-type question for $y=2$). Bounded $h_p\le B$ has only finitely many primes (each $h$ gives primes dividing $\gcd(2^h-1,3^h-1)$), so cannot give $\mu\to\infty$. For growing $y(P)$, the count of shifted smooth primes $p=1+\prod_{r\le y}r^{e_r}$ is far beyond current technology (Baker–Harman gives large prime factors of $p-1$ for a positive proportion, the opposite direction). Thus no unconditional $\mu\to\infty$ is known for these subfamilies.
* **$h_p$ prime, or $h_p$ pairwise coprime, or safe-prime-like ($p-1=2q$).** All involve open questions about primes with restricted $p-1$/$h_p$; no infinitude proof is known (even safe primes are open). These would make (ii) trivial (if $h_p$ prime, any two distinct $h$'s are coprime; collisions only when $h_{p_1}=h_{p_2}=r$, which is rare/finite-ish) but are unavailable.
* **Restrict to $h_p$ with all prime factors $>R$ (for fixed $R$).** Positive density for fixed $R$ as above (exclude $r\mid h_p$ for $r\le R$), so (i) holds. But for $R$ fixed, $\mu$ includes many primes $p$ with $p\equiv1\bmod r$ for large $r$; the residual (ii) is the original hard problem. If one tries to take $R$ growing with $P$, the set of primes avoiding all small divisors of $h_p$ becomes sparse/unknown (it is an Artin-type sifted set; even infinitude is not proved by fixed-field Chebotarev).

**Conclusion for subfamilies:** there is no known unconditional subfamily $\mathcal P$ for which (i) and (ii) hold in the *unconditioned* form of the prompt. The only unconditional (i)+(ii)-type result is the conditioned residual bound of Lemma 2, which applies to every subfamily/class with $\mu_C\ge c\ln\ln P$ and does not depend on the choice of $\mathcal P$.

---

## 8. What would suffice, and honest verdict

**What is proved unconditionally here (new, partial):**
1. Lemma 1 (periodic equidistribution) with corrected $L=\operatorname{lcm}(\ell_P,M_{R,P})$.
2. Lemma 2: for $R>P^{1/2}$ (e.g. $R=P/\ln\ln P$) and $M=M_{R,P}$, the residual collision sum satisfies $E_M(P)\ll P^2/(R^2\log R)\ll(\ln\ln P)^2/\ln P=o((\ln\ln P)^2)$; all $r^e$ and $r_1r_2$ terms vanish in this regime.
3. Consequently, for every class $C$ with $\mu_{\pm,C}(P)\ge c\ln\ln P$, Chebyshev gives a bad-centre fraction $O(1/\ln\ln P)=O(1/\ln\ln\ln X)$ inside that class, under the periodic error $o(N)$.
4. Exact counterexamples showing the class dependence is real: $(1,0)$ has $\mu_-(C)\le\pi(P)/R=O(\ln\ln P/\ln P)\to0$; $(0,0)$ has $\mu_+(C)=0$ for $R\ge2$; $(0,0)$ for $-$ has all centres excluded by $5\cdot7\cdot11\mid c-1$.

**What remains open (the wall):** controlling the fraction of classes mod $M_{R,P}$ with small conditional mean, i.e. Hypothesis (H) of §5. This is equivalent to an Erdős–Kac lower-tail/ concentration statement for $\omega(2^{a_0}3^{b_0}\pm1)$ over a grid of exponents modulo $M$, or to the original $\lambda(p,r)$ collision equidistribution for $r\le R$ when averaging over classes. No large-sieve, character-sum, BV, Erdős–Pomerance, Bourgain–Konyagin or double-counting argument in the literature supplies it; even GRH-effective Chebotarev only reaches $r\lesssim P^{1/8}/\mathrm{polylog}\,P$ for the Kummer fields $K_{r,t}$ and leaves the range $[P^{1/8},P/\ln\ln P]$ entirely open.

**Verdict.** The Turán–Kubilius + conditioning route does **not** yet give an unconditional proof of $M(X)=o((\ln X)^2)$ or of the saving $1/\ln\ln\ln X$. It does give a clean partial lemma that removes the residual collision sum once $R$ is chosen near $P$, and it isolates the remaining obstruction precisely as a class-concentration/Erdős–Kac theorem for the sequences $2^{a_0}3^{b_0}\pm1$. Any future proof must either prove (H) (or an equivalent global Turán–Kubilius concentration without conditioning), or find an average Chebotarev/large-sieve theorem for power-residue collisions up to $r=P^{1-o(1)}$; neither is currently available.

---

## 9. Reproduction / files

Theory-only note; no new computations were run for this front. The arithmetic inequalities used above are elementary and standard:
- $M_{R,P}\mid\operatorname{lcm}(1,\dots,P)$ and $\log M_{R,P}\le\pi(R)\log P$;
- for $R=P/\ln\ln P$: $R>\sqrt P$ and $P^2/(R^2\log R)=O((\ln\ln P)^2/\ln P)$;
- Kummer degree/discriminant cube: $[K_{r,t}:\mathbb Q]\le r(r-1)$ and $\log|\operatorname{disc}K_{r,t}|\ll r^2\log r$;
- explicit classes $(1,0)$ and $(0,0)$ as in §2.2.

If a short verification script is desired, the key numerical facts are checked with
`scripts/verify_frontF_bounds.py` (stdlib only; **ALL FRONT F BOUND ASSERTS PASS**, log
`scripts/verify_frontF_bounds_log.txt`). The main deliverable is this note and the log entry in
`QWEN_NOTES_891.md` (F18–F21, §13).

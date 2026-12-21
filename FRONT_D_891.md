# Front D — Unconditional bounds beyond $O((\ln X)^2)$ for $M$ and $M_{+1}$: what is, and is not, reachable

*(Front 3 of the 2026-12-21 continuation session. Companion to `FRONT_A_891.md` — §6 of that file
declares the gap for $(S_{-1})$; this note makes the **bound-strength accounting** precise: what
unconditional upper bounds exist, what the conjectural shape is, and why no improvement is reachable
with current technology. Everything labelled HEURISTIC is numerical evidence or conjecture, never proof.)*

## 1. Setup

$M(X) = \#\{c = 2^a3^b \le X,\ a,b \ge 1 : \omega(c-1) \le 2\}$, $M_{+1}(X)$ the same with $c+1$,
$D(X)$ the diagonal count, $B_2(X)$ the bad-start count ($P_2 = 6$). Centre-count identity
(`FRONT_A_891.md` §1):

$$\pi_3(X) := \#\{2^a 3^b \le X,\ a,b \ge 1\} = \frac{(\ln X)^2}{2\ln 2\,\ln 3} + O(\ln X) = 0.656599\,(\ln X)^2 + O(\ln X).$$

(Check: $\pi_3(10^{18}) = 1{,}128$ predicted vs $1{,}081$ measured centres — the $O(\ln X)$ term.)

## 2. What is unconditionally provable today

**(T1) Trivial bound.** $M(X),\, M_{+1}(X),\, D(X) \le \pi_3(X) = 0.656599\,(\ln X)^2 + O(\ln X)$.
Via Corollary A1b, $B_2(X) \le M_{+1}(X) + 5M(X+5) \le 6\,\pi_3(X) + O(\ln X) =
\mathbf{3.939593}\,(\ln X)^2 + O(\ln X)$ — note $3.939593 = 3/(\ln 2 \ln 3)$ is (up to rounding)
the naive constant of `QWEN_NOTES` §1: the trivial reduction route recovers no better than the naive
sieve, as it must.

**(T2) Engine bound (Theorem 2, certified).** $B_2(X) \le 1.303088\,(\ln X)^2 + O(\ln X)$
unconditionally — a $3.02\times$ improvement over (T1), via CRT/Zsigmondy kills. This remains the
best unconditional bound on $B_2$; nothing in Front A/D improves it.

**(T3) That is all.** No unconditional bound of the shape $M(X) = o((\ln X)^2)$, $M(X) = O(\ln X)$,
or even $M(X) \to \infty$ (a *lower* bound) is known; see §4.

## 3. Conjectural shape (HEURISTIC — labelled, with finite-size checks)

Working model: centres behave like random integers $m \equiv 5 \pmod 6$ with respect to $\omega$
(Erdős–Kac with AP conditioning; validated numerically in `FRONT_A_891.md` §5.2 for $c-1$).
With $\lambda(X) = \ln\ln X + M_{\rm ert} - \tfrac56$, $M_{\rm ert} = 0.2614972128$:

$$P(\omega \le 2) = e^{-\lambda}\Big(1 + \lambda + \tfrac{\lambda^2}{2}\Big)
\quad\Longrightarrow\quad
M(X) \;\approx\; \pi_3(X)\cdot e^{-\lambda(X)}\Big(1 + \lambda(X) + \tfrac{\lambda(X)^2}{2}\Big).$$

Finite-size validation against the measured data (`FRONT_A_891.md` §5.2):

| $X$ | model $M$ (centre count $\times P$) | measured $M$ |
|---|---|---|
| $10^{12}$ | 226 | 242 |
| $10^{15}$ | 319 | 325 |
| $10^{18}$ | 421 | 418 |

(the $10^6$ row is excluded: the 455-fact inflates $M$ there, `FRONT_A` §9.1). The model tracks the
data within $\sim 7\%$ at $10^{18}$ — evidence, not proof.

Asymptotic shape: since $e^{-\lambda} = e^{5/6 - M_{\rm ert}}/\ln X$ and $1 + \lambda + \lambda^2/2
\sim \lambda^2/2$,

$$M(X) \;\sim\; \frac{e^{5/6 - M_{\rm ert}}}{4\ln 2\,\ln 3}\,(\ln X)(\ln\ln X)^2
\;=\; 0.581588\,(\ln X)(\ln\ln X)^2 \qquad (X \to \infty),$$

i.e. **conjecturally $M(X) = \Theta(\ln X \,(\ln\ln X)^2) = o((\ln X)^2)$** — the $(S_{-1})$ hypothesis.
Caveat: at $10^{18}$ ($\lambda = 3.15$) the $\lambda^2/2$ asymptotic gives $336$ vs. $418$ measured ($\sim 1.24\times$ low) because the $1 + \lambda$ terms are still comparable; the finite-$\lambda$
formula of §3 is the working heuristic, the asymptotic only the limiting shape. (The asymptotic
constant is $e^{5/6 - M_{\rm ert}}/(4\ln2\ln3) = 0.581588$, asserted in `verify_frontD.py` — audit fix 2026-12-21 corrected the sign flip $M_{\rm ert} - 5/6 \to 5/6 - M_{\rm ert}$, which had previously given `0.185321`.)

$M_{+1}$: same shape but a *smaller* constant — the subgroup obstruction (`FRONT_A` §5.4)
deterministically deletes the 155 obstructed primes $p \le 10^4$ from $c+1$ (removing $\ge 0.16$
mean units of $\omega$). The earlier "unexplained tail anomaly" ($\approx 0.4$ units) was
**resolved** in `FRONT_A` §5.4: the uniform baseline $\ln\ln X$ must be replaced by the triangle
baseline $\mathbb{E}[\ln\ln c] = 3.2455$ (vs $3.7244$), and combining the $p\le 10^4$ subgroup law
with the triangle tail matches both means within $0.07$. No clean constant is claimed for
$M_{+1}$; the data trend ($0.809 \to 0.442$) supports $M_{+1} = o((\ln X)^2)$ as a density
statement only.

## 4. Why no unconditional improvement is reachable (the honest list)

1. **Even $M(X) \to \infty$ is open.** It would require infinitely many centres with $c-1$ prime or
   semiprime. Infinitude of primes of the form $2^a 3^b - 1$ is open (the one-parameter Mersenne
   subfamily $2^a - 1$ is already open); no known method forces $\omega \ge 3$ on *any*
   positive-density family of $2^a3^b - 1$. Searches 2026-12-21 found no published lower bound on
   $\omega(2^a3^b \pm 1)$ of any strength.
2. **No Erdős–Kac theorem exists** for $\{2^a3^b - 1\}$ or $\{2^a3^b + 1\}$; the mean-$\omega$
   matches in §5.2/§5.4 of `FRONT_A` are first-moment numerics only, and no conditional theorem
   (GRH included) converts them into one.
3. **Zsigmondy/CRT (the engine's weapon) does not apply.** $2^a 3^b - 1$ is not of the form
   $u^n - v^n$ for general $(a,b)$; there is no cyclotomic algebraic factorisation to kill
   (FRONT_A §6.1).
4. **S-unit equation machinery is circular here.** Evertse–Győry/Herrmann–Siksek solve
   $x + y = 1$ in $S$-units for *fixed* $S$; the prime set $S$ dividing $c-1$ is part of the
   unknown. Baker-type methods give effectiveness only for bounded $|S|$.
5. **GRH/Chebotarev give no multiplicative leverage** (FRONT_A §6.4): the obstruction is the
   multiplicative structure of $2^a3^b \mp 1$, not primes in APs.
6. **Størmer/Pillai territory is close but not ours.** Størmer's theorem (consecutive 3-smooth
   numbers, via Pell) and the Pillai survey (Waldschmidt) classify *smoothness* coincidences;
   $\omega(c\pm1) \le 2$ is a far weaker condition with no known classification.

## 5. Verdict and speculative routes (LABELLED SPECULATIVE)

**Verdict:** with current technology the unconditional ceiling for $M$, $M_{+1}$ and hence for the
Front A route is $O((\ln X)^2)$ — and the only known unconditional improvement anywhere in the
problem is the engine's CRT bound (T2) on $B_2$ itself, which does not factor through $M$. The
conditional theorem (Theorem A2) remains the only route to $o((\ln X)^2)$, and it rests on
hypotheses that are plausible but unproved, with the $+1$ side structurally harder (§3).

Speculative routes, in ascending order of ambition (none attempted this session):

- **(S1)** An average-of-$\omega$ theorem for $\{2^a3^b - 1\}$ over boxes $a,b \le A$: even
  $\frac{1}{A^2}\sum \omega(2^a3^b-1) \sim \ln\ln$-type first-moment results would be new and would
  feed a Chebyshev-type upper bound on $M$. The subgroup diagnostic (`FRONT_A` §5.4) is exactly the
  per-prime input such a theorem would need; the unexplained $p > 10^4$ tail anomaly is the main
  obstacle.
- **(S2)** A sieve upper bound for the number of centres with $c-1$ prime (Chen-type switching
  requires control of $2^a3^b - 1 \bmod p$ uniformly — the same obstruction as §4.1).
- **(S3)** Effective $S$-unit results with $|S| \le k$ uniformly in $(a,b)$: would bound the
  $k$-smooth part of $c-1$ but cannot rule out large-prime contributions, so it cannot reach
  $\omega \le 2$ directly.

**Bottom line:** the gap between (T1) and the conjectural $\Theta(\ln X (\ln\ln X)^2)$ is not a
technique refinement away — it is the $2^a3^b \pm 1$ factorisation problem itself, in its entirety.

## 6. Reproduction

All numerics quoted here come from `scripts/explore_891_frontA.py`, `scripts/measure_Mplus1_891.py`,
`scripts/omega_plus1_diagnostic.py` (see `FRONT_A_891.md` §8). Every constant in this file is
re-asserted by `scripts/verify_frontD.py`: $1/(2\ln2\ln3) = 0.656599$, $3/(\ln2\ln3) = 3.939593$,
$e^{5/6 - M_{\rm ert}}/(4\ln2\ln3) = 0.581588$, the finite-$\lambda$ model values 226/319/421, and
the $k{=}7$ bad-start band arithmetic (9,189,180 automatic + 7,124,460 sporadic = 16,313,640).
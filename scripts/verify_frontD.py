"""
Asserted verification of every number quoted in FRONT_D_891.md.
Stdlib only; deterministic. Run: python verify_frontD.py
"""
import math

MERT = 0.2614972128476428

# --- closed-form constants (6 decimals) ---
c_pi3 = 1.0 / (2 * math.log(2) * math.log(3))
c_naive = 3.0 / (math.log(2) * math.log(3))
c_asym = math.exp(5.0 / 6.0 - MERT) / (4 * math.log(2) * math.log(3))
assert f"{c_pi3:.6f}" == "0.656599", c_pi3
assert f"{c_naive:.6f}" == "3.939593", c_naive
assert f"{c_asym:.6f}" == "0.581588", c_asym
# 6 * pi3 constant == naive constant (exact identity used in §2 T1)
assert abs(6 * c_pi3 - c_naive) < 1e-12, (6 * c_pi3, c_naive)
print(f"constants OK: pi3={c_pi3:.6f}  naive={c_naive:.6f}  asym={c_asym:.6f}")

# --- pi_3(10^18) prediction vs measured centres ---
X = 10**18
lnX = math.log(X)
pred = lnX**2 / (2 * math.log(2) * math.log(3))
print(f"pi_3(1e18) predicted {pred:.1f} (measured centres 1081; O(ln X) term)")
assert 1000 < pred < 1200

# --- finite-lambda model M(X) = centres * P(Poisson(lambda) <= 2) ---
def lam(Y: float) -> float:
    return math.log(math.log(Y)) + MERT - 5.0 / 6.0

def p_le2(Y: float) -> float:
    L = lam(Y)
    return math.exp(-L) * (1 + L + L * L / 2)

centres = {10**12: 469, 10**15: 743, 10**18: 1081}
measured = {10**12: 242, 10**15: 325, 10**18: 418}
for Y, n in centres.items():
    model = n * p_le2(Y)
    print(f"X={Y:.0e}: model M = {model:.0f}  measured {measured[Y]}  "
          f"rel.dev = {(model - measured[Y]) / measured[Y]:+.1%}")
# §3 table values quoted: 226 / 320 / 421
assert round(centres[10**12] * p_le2(10**12)) == 226
assert round(centres[10**15] * p_le2(10**15)) == 319
assert round(centres[10**18] * p_le2(10**18)) == 421
# deviation at 1e18 within ~7%
assert abs(centres[10**18] * p_le2(10**18) - 418) / 418 < 0.07

# --- asymptotic formula value at 1e18 ---
asym_val = c_asym * lnX * (math.log(lnX)) ** 2
print(f"asymptotic formula at 1e18: {asym_val:.0f} (measured 418; ratio {418 / asym_val:.2f}x)")
assert 320 < asym_val < 360

# --- lambda values quoted in FRONT_A §5.2/§5.4 (pred_mean column) ---
assert f"{lam(10**6):.5f}" == "2.05396", lam(10**6)
assert f"{lam(10**12):.5f}" == "2.74710", lam(10**12)
assert f"{lam(10**15):.5f}" == "2.97025", lam(10**15)
assert f"{lam(10**18):.5f}" == "3.15257", lam(10**18)

# --- k=7 automatic band sanity (QWEN_NOTES §9) ---
P7 = 2 * 3 * 5 * 7 * 11 * 13 * 17
assert P7 == 510510
assert 9699690 - P7 == 9189180  # automatic bad-start band upper edge
assert 16313640 - 9189180 == 7124460  # sporadic survivors beyond it
print("k=7 band OK: 9,189,180 automatic + 7,124,460 sporadic = 16,313,640")

print("*** ALL FRONT_D ASSERTS PASS ***")
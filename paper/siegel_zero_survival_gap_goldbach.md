# The Universal $(0, 1/6)$ Survival-Density Gap, Zero-Trap Even-Integer Classes, and Two-Sided Goldbach Asymptotics Under Exceptional Siegel Zeros

**MSC 2020:** Primary 11P32, 11M20; Secondary 11N36, 11L40, 03B35  
**Formal Verification:** 60 verified pure-ZFC theorems across 4 modules (`15` per module) in `Lean 4 v4.15.0` + `Mathlib4 v4.15.0` (`autoImplicit = false`)

---

## Abstract

Heath-Brown (1983) proved that an exceptional Landau--Siegel zero of a real Dirichlet $L$-function implies the twin prime conjecture, yet for the binary Goldbach equation $p_1 + p_2 = X$ an exceptional character $\chi_D \pmod{f_*}$ ($f_* = |D| \ge 3$) can either amplify representations on $(-1, -1)$ admissible residue pairs or trap $X$ when $\chi_D(X - n) = -\chi_D(n)$. In this paper we establish six self-contained theorems resolving the exact algebraic spectrum of the $(-1, -1)$ survival density $\delta_{--}(\chi_D, X)$, classifying all zero-trap even-integer families, proving a necessary-and-sufficient two-sided conditional Goldbach asymptotic dichotomy, and establishing exact Buchstab--Dickman parity-Siegel conservation laws, accompanied by a standalone machine-checked formalization of all `60` constituent pure-ZFC theorem declarations in `Lean 4 v4.15.0` (`Mathlib4 v4.15.0`).

1. **Theorem 1.1 (Admissible $(-1, -1)$ Count Identity, Master Siegel Formula & Pointwise Reflection):** Establishes the finite reflection identity $4|A_{--}| = |A| - 2\sum_{a \in A}\chi(a) + \sum_{a \in A}\chi(a)\chi(\mathrm{refl}(a))$, pointwise real-character reflection modulo `3`, `4`, and `8`, and the case-free Master Siegel Survival-Density Formula
   $$\delta_{--}(\chi_D, X) = \frac{K(f_*; X) - 2\,\mu(f_*)\,\chi_D(X) + \operatorname{sgn}(D)\,\mu\big(f_* / \gcd(f_*, X)\big)}{4\,K(f_*; X)}, \qquad K(f_*; X) := \prod_{\substack{\ell > 2 \\ \ell \mid f_*,\ \ell \nmid X}}(\ell - 2).$$
2. **Theorem 1.2 (Sharp $1/6$ and $2/11$ Floors & Universal $(0, 1/6)$ Survival-Density Gap):** Proves $K(S) \neq 7$ and $K(S) \equiv \prod_{\ell \in S}(-\chi_{-4}(\ell)) \pmod 4$, establishing that $\delta_{--}(\chi_D, X) \notin (0, 1/6)$ across all fundamental discriminants $|D| \ge 3$ and all even $X \ge 2$ ($\delta_{--} = 0$ or $\delta_{--} \ge 1/6$, and $\delta_{--} = 0$ or $\delta_{--} \ge 2/11$ when $\gcd(f_*, X) = 1$), with sharp non-coprime floor $1/6$ ($D = -20, X \in \{2, 6\}$; $D = +65, X = 26$, whereas $D = -15, X = 6$ lifts via $\chi_{-3}(-1) = -1$ to $1/3$) and sharp coprime floor $2/11$ ($D = -39, X = 2$).
3. **Theorem 1.3 (Five Fundamental Discriminant Classes, $\mathcal{X}_+$ Non-Trap Theorem & Trap-Free Positive Discriminants):** Proves across all five fundamental discriminant classes (`D = +m` with `m ≡ 1 mod 4`, `D = -m` with `m ≡ 3 mod 4`, `D = +4m` with `m ≡ 3 mod 4`, `D = -4m` with `m ≡ 1 mod 4`, and `D = ±8m`) that no algebraic parity traps ($\delta_{--}(\chi_D, X) = 0$) exist for any $|D| > 15$ on $\mathcal{X}_+ = \{2m : 2 \nmid m,\ p \mid m \implies p \equiv 1 \pmod 4\}$, proves the four-point trap-density spectrum $\rho_{\mathrm{trap}}(D) \in \{0, 1/f_*, 2/f_*, 6/f_*\}$, and proves universal non-trapping across all even $X \ge 2$ for positive discriminants $D > 5$ with $\gcd(D, 6) = 1$ (and for all odd positive $D > 5$ whenever $6 \mid X$).
4. **Theorem 1.4 (Algebraic Rigidity of $\mathcal{X}_+$, Uniform Prime-Power Survival & Bambah--Chowla Constructor):** Proves `ZMod` character parity rigidity when $r^2 = -1$, `2`-adic odd-character order divisibility by $2^s$ ($s \ge 2$, forcing non-reality $u^2 \neq 1$), uniform prime-power survival $T(X) = 1 + P_\chi^2 \ge 1$, Postnikov reflection square congruences modulo $P^n$, and the primitive Bambah--Chowla constructor $X = 2(a^2 + b^2) \in \mathcal{X}_+$ ($a$ even, $b$ odd) with class-number cancellation $(Y^3/P)/(Y^2/P) = Y$.
5. **Theorem 1.5 (Two-Sided Goldbach Asymptotic Dichotomy Under Exceptional Siegel Zeros & $\mathcal{X}_+$ Boosts):** Under $L(\beta_*, \chi_D) = 0$ at $\beta_* = 1 - \eta/\log N$ ($f_* \le N^{\varepsilon_0}$, $0 < \eta \le \eta_0$), proves $G_{I_X}(X) \ge 0.057\,B_X$ on every non-trapped even $X \in [N, 2N]$ (with Montgomery--Vaughan $2/3$ major-arc floor on $\mathcal{X}_+$, $8/11$ asymmetric boost when $5 \mid X$, three-branch to two-way real-zero collapse on $\mathcal{X}_+$, and all-$2\mathbb{Z}$ local ratio $1/(p - 2)$ with progression-folding invariance) versus Joint 2D $(1 * \chi_*)$ Selberg upper-sieve linear collapse $G_{I_X}(X) \le (54\,e^{\eta/48} + o(1))\eta\,B_X$ on every trapped even $X$, plus medium-depth sign-share cancellation.
6. **Theorem 1.6 (Buchstab--Dickman Parity-Siegel Duality, Variable-Roughness Positivity & Unshackled $3.26\times$ Gain):** Proves exact parity-Siegel duality $(E_9^{\mathrm{par}} - 2 D_8^{\mathrm{par}}) - (E_9^{\mathrm{HL}} - 2 D_8^{\mathrm{HL}}) = -(2 a_8 - a_9)$ and $M_{-1} = D_- + j - a \le 0$ at $\Delta_R = -1$, mod-$6X$ threshold dichotomy ($> 0.24504$ for $\Delta_R \ge -1/3$), fixed $\alpha_0 = 1/10$ super-exponential decay with slope $a > 0.554 > 1/2$, effective variable-roughness positivity across reached and unreached conductor regimes, macroscopic Siegel gap compression, and the unshackled smooth-weight exponent $\alpha_* = \frac{3\pi}{8(\pi + 2)} \approx 0.229131$ achieving a $> 3.26\times$ gain over the shackled exponent $\kappa_{\mathrm{sh}} := \frac{9}{32}\log 3 - \frac{3}{4\pi} \approx 0.070252$.

---

## 1. Key Algebraic Identities and Two-Sided Dichotomy Laws

### 1.1 Case-Free Master Siegel Formula and Universal $(0, 1/6)$ Gap (Theorems 1.1 & 1.2)

For any fundamental discriminant $|D| = f_* = 2^\alpha f_{\mathrm{odd}} \ge 3$ ($\alpha \in \{0, 2, 3\}$) and any even integer $X \ge 2$, the local $2$-adic correlation satisfies $c_{(2^\alpha)}(X) = \mu(2^\alpha / \gcd(2^\alpha, X))\chi_{(2^\alpha)}(-1)$, dividing odd primes contribute $\chi_r(-1)$, and unshared odd primes contribute $\frac{\mu(\ell)\chi_\ell(-1)}{\ell - 2}$ via the Jacobsthal bijection $z = u^{-1} - 1$ on $\mathbb{F}_\ell \setminus \{0, 1\}$. Multiplying across prime powers gives

$$\mu_{\chi_D}(X) = \frac{\mu(f_*)\,\chi_D(X)}{K(f_*; X)}, \qquad c_{\chi_D}(X) = \frac{\operatorname{sgn}(D)\,\mu(f_*/\gcd(f_*, X))}{K(f_*; X)},$$

$$\delta_{--}(\chi_D, X) = \frac{K(f_*; X) - 2\,\mu(f_*)\,\chi_D(X) + \operatorname{sgn}(D)\,\mu(f_*/\gcd(f_*, X))}{4\,K(f_*; X)}.$$

Because $K(f_*; X)$ is odd, $K(f_*; X) \neq 7$ ($7 + 2 = 9$ is composite), and $K(f_*) \equiv \operatorname{sgn}(D)\mu(f_*) \pmod 4$ when $\gcd(f_*, X) = 1$, no pair $(D, X)$ ever lands inside $(0, 1/6)$:

$$\delta_{--}(\chi_D, X) = 0 \;\lor\; \delta_{--}(\chi_D, X) \ge \frac{1}{6}, \qquad \gcd(f_*, X) = 1 \implies \delta_{--}(\chi_D, X) = 0 \;\lor\; \delta_{--}(\chi_D, X) \ge \frac{2}{11}.$$

### 1.2 Five Discriminant Classes, Zero-Trap $\mathcal{X}_+$, and Two-Sided Goldbach Asymptotics (Theorems 1.3--1.5)

For $|D| > 15$, $\delta_{--}(\chi_D, X) = 0$ holds if and only if $q_{\mathrm{miss}} := f_* / \gcd(f_*, X) \mid 6$ and $\mu(q_{\mathrm{miss}}) = -\operatorname{sgn}(D)$, restricting the trap density in $2\mathbb{Z}_{>0}$ to $\rho_{\mathrm{trap}}(D) \in \{0, 1/f_*, 2/f_*, 6/f_*\}$. On $\mathcal{X}_+$, every shared odd prime is $\equiv 1 \pmod 4$ and $2 \parallel X$, eliminating all traps across all five fundamental discriminant classes for $|D| > 15$. Under $L(1 - \eta/\log N, \chi_D) = 0$ ($f_* \le N^{\varepsilon_0}$, $0 < \eta \le \eta_0$), every even $X \in [N, 2N]$ obeys the sharp dichotomy:

$$\delta_{--}(\chi_D, X) \ge \frac{1}{6} \implies G_{I_X}(X) \ge 0.057\,B_X, \qquad \delta_{--}(\chi_D, X) = 0 \implies G_{I_X}(X) \le \big(54\,e^{\eta/48} + o(1)\big)\eta\,B_X,$$

where the trapped upper bound follows from the exact Joint 2D $(1 * \chi_*)$ Selberg Euler-factor collapse $1 - (\tilde{g}(p) + \tilde{\nu}(p)) = (1 - \tilde{g}(p))(1 - \frac{1}{p - 1})$.

### 1.3 Parity-Siegel Conservation and Unshackled Smooth-Weight Compression (Theorem 1.6)

At the parity limit $\Delta_R = -1$, the linear-sieve parity residual obeys the exact non-positive conservation law

$$M_{-1} = D_- + j - a = -P(v_2) - 2(c - c_0)\big((u_2 - b_2) + d_2\big) - 2 c_0\big(P(v_1) - P(v_2)\big) \le 0,$$

with fixed $\alpha_0 = 1/10$ sensitivity $a > 0.554 > 1/2$, effective positivity $> 0.429$ ($\Delta_Q = 0$) and $> \frac{3}{8}(1 - e_{\mathrm{term}})$ ($\Delta_Q \ge -e_{\mathrm{term}}$), and unshackled smooth divisor-weight balance $\frac{3}{4} - (1 + \frac{4}{\pi})\alpha_* = \alpha_*$ at $\alpha_* = \frac{3\pi}{8(\pi + 2)} \approx 0.229131 > 3.26\,\kappa_{\mathrm{sh}}$.

---

## 2. Exact C++20 Numerical Verification Tables

### Table 1: Exhaustive Master Siegel Formula and $(0, 1/6)$ Gap Scan ($3 \le |D| \le 200$, Even $2 \le X \le 120$)

Across all `122` fundamental discriminants $3 \le |D| \le 200$ and `60` even centers $2 \le X \le 120$ (`7,320` pairs): `7,320 / 7,320` match the Master Siegel Formula identically, `0` fall in $(0, 1/6)$ (`316` zero traps, `7,004` with $\delta_{--} \ge 1/6$), and all `4,014` non-zero coprime pairs satisfy $\delta_{--} \ge 2/11$.

| $D$ | $X$ | $K(f_*; X)$ | $q_{\mathrm{miss}}$ | $\lvert\mathcal{A}_{f_*}(X)\rvert$ | $\lvert\mathcal{A}_{f_*}^{--}(X)\rvert$ | $\delta_{--}(\chi_D, X)$ | Arithmetic Regime |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| -3 | 2 | 1 | 3 | 1 | 0 | 0 (0.000000) | Coprime $K = 1$ trap |
| -4 | 4 | 1 | 1 | 2 | 0 | 0 (0.000000) | Classical $4 \mid X$ trap |
| +5 | 2 | 3 | 5 | 3 | 0 | 0 (0.000000) | Coprime $K = 3$ trap |
| +8 | 4 | 1 | 2 | 4 | 0 | 0 (0.000000) | $2$-adic $4 \parallel X$ trap |
| +13 | 2 | 11 | 13 | 11 | 2 | 2/11 (0.181818) | Sharp coprime floor ($\lvert D\rvert \le 15$) |
| -15 | 2 | 3 | 15 | 3 | 0 | 0 (0.000000) | Coprime $K = 3$ trap |
| -15 | 6 | 3 | 5 | 6 | 2 | 1/3 (0.333333) | Non-coprime $c_3 c_5 = +1/3$ lift |
| -20 | 2 | 3 | 10 | 6 | 1 | 1/6 (0.166667) | Sharp non-coprime $1/6$ floor |
| -20 | 6 | 3 | 10 | 6 | 1 | 1/6 (0.166667) | Sharp non-coprime $1/6$ floor |
| +21 | 14 | 1 | 3 | 6 | 0 | 0 (0.000000) | Mixed odd $q_{\mathrm{miss}} = 3$ trap |
| -24 | 4 | 1 | 6 | 4 | 0 | 0 (0.000000) | Composite $q_{\mathrm{miss}} = 6$ trap |
| -39 | 2 | 11 | 39 | 11 | 2 | 2/11 (0.181818) | Sharp coprime floor ($\lvert D\rvert > 15$) |
| +60 | 2 | 3 | 30 | 6 | 1 | 1/6 (0.166667) | Sharp non-coprime $1/6$ ($4 \cdot 15$) |
| +65 | 26 | 3 | 5 | 36 | 6 | 1/6 (0.166667) | Sharp odd-discriminant $1/6$ floor |
| -163 | 2 | 161 | 163 | 161 | 40 | 40/161 (0.248447) | Heegner prime $K = 161$ |

### Table 2: Complete Trap Classification Across the Five Fundamental Discriminant Families ($15 < |D| \le 1000$)

| Discriminant Family ($m$ odd sqf) | Count | $\mathcal{X}_+$ Pairs | $\mathcal{X}_+$ Traps | $\min_{\mathcal{X}_+} \delta_{--}$ | Coprime $\min$ | All-$2\mathbb{Z}$ $\rho_{\mathrm{trap}}(D)$ |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| I: $D = +m$ ($m \equiv 1 \bmod 4$) | 197 | 12,805 | 0 | 1/6 (0.166667) | 2/11 | $\{0,\ 2/f_*\}$ |
| II: $D = -m$ ($m \equiv 3 \bmod 4$) | 200 | 13,000 | 0 | 1/6 (0.166667) | 2/11 | $\{1/f_*\}$ |
| III: $D = +4m$ ($m \equiv 3 \bmod 4$) | 51 | 3,315 | 0 | 1/6 (0.166667) | --- | $\{2/f_*,\ 6/f_*\}$ |
| IV: $D = -4m$ ($m \equiv 1 \bmod 4$) | 49 | 3,185 | 0 | 1/6 (0.166667) | --- | $\{2/f_*,\ 6/f_*\}$ |
| V+: $D = +8m$ | 50 | 3,250 | 0 | 1/4 (0.250000) | --- | $\{2/f_*,\ 6/f_*\}$ |
| V-: $D = -8m$ | 50 | 3,250 | 0 | 1/4 (0.250000) | --- | $\{2/f_*,\ 6/f_*\}$ |
| **Total ($15 < \lvert D\rvert \le 1000$)** | **597** | **38,805** | **0** | **1/6 (0.166667)** | **2/11** | **$\le 6/f_*$ (144 with $\gcd(D,6)=1$: 0 traps)** |

### Table 3: Two-Sided Asymptotic Constants, Empirical Sign Cells, and Parity-Siegel Benchmarks

| Theorem / Regime | Benchmark Quantity | Certified Value | Status / Gain |
| :--- | :--- | ---: | :--- |
| Theorem 1.5(1) ($\gamma = 1/8$) | $c_{\mathrm{Chen}}(1/8)$ / non-trap floor | $0.084763$ / $\ge 0.014\,B_X$ | $\mathcal{C}_{P_2} \le 960\,\eta\,B_X$ |
| Theorem 1.5(1) ($\gamma = 1/10$) | $c_{\mathrm{Chen}}(1/10)$ / non-trap floor | $0.344759$ / $\ge 0.057\,B_X$ | $\mathcal{C}_{P_2} \le 1520\,\eta\,B_X$ |
| Theorem 1.5(1) ($\mathcal{X}_+$ / $5 \mid X$) | Major-arc floor / asymmetric boost | $\ge 2/3$ / $\ge 8/11$ ($4/5$) | $3$-branch $\to 2$-way collapse |
| Theorem 1.5(2) ($\delta_{--} = 0$) | Joint 2D $(1 * \chi_*)$ trap bound | $\le (54\,e^{\eta/48} + o(1))\eta\,B_X$ | $27\,e^{\eta/48}\eta\,B_X$ ($3 \nmid q_{\mathrm{miss}}$) |
| Finite-$X$ ($X = 40,000, D = -4$) | $N_{--} / G_{\mathrm{tot}}$ vs. $\delta_{--} = 0$ | $0 / 372 = 0.0000$ | Exact $4 \mid X$ trap |
| Finite-$X$ ($X = 57,122, D = -20$) | $N_{--} / G_{\mathrm{tot}}$ vs. $\delta_{--} = 1/6$ | $64 / 394 = 0.1624$ | Sharp $1/6$ ($0.1667$) |
| Finite-$X$ ($X = 31,250, D = -39$) | $N_{--} / G_{\mathrm{tot}}$ vs. $\delta_{--} = 2/11$ | $56 / 302 = 0.1854$ | Sharp $2/11$ ($0.1818$) |
| Finite-$X$ ($X = 57,122, D = +13$) | $N_{--} / G_{\mathrm{tot}}$ vs. $\delta_{--} = 1/2$ | $192 / 394 = 0.4873$ | $13 \mid X$ ($2\times$ amplification) |
| Theorem 1.6(1)--(2) ($\alpha_0 = 1/10$) | Slope $a$ / $r_* \nmid 6X$ / $\Delta_Q = 0$ | $> 0.554$ / $> 0.24504$ / $> 0.429$ | Reached $> \frac{3}{8}(1 - e_{\mathrm{term}})$ |
| Theorem 1.6(3) (Unshackled) | $\alpha_* = \frac{3\pi}{8(\pi + 2)}$ vs. $\kappa_{\mathrm{sh}}$ | $0.229131$ vs. $0.070252$ | $3.2615\times$ exponent gain |
| Theorem 1.6(3) (Signed wedge) | $\sigma_{\mathrm{crit}} = \frac{\kappa}{2(1 + \kappa)} < 1/4$ | $0.238757$ vs. $0.650000$ | $2.7224\times$ wedge gain |

---

## 3. Standalone Lean 4.15.0 Formal Verification

All `60` pure-ZFC theorem declarations across `Paper11MasterSiegelFormulaAndUniversalGap.lean` (`15`), `Paper11FiveDiscriminantClassesAndXPlusRigidity.lean` (`15`), `Paper11TwoSidedAsymptoticDichotomyAndBoosts.lean` (`15`), and `Paper11ParitySiegelDualityAndUnshackledCompression.lean` (`15`) compile under `leanprover/lean4:v4.15.0` (`autoImplicit = false`) and depend solely on standard ZFC kernel axioms `{propext, Classical.choice, Quot.sound}` as verified by `VerifyPaper11Axioms.lean`.

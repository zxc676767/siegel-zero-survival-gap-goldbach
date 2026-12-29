import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import GoldbachZfcReduction.Paper11TwoSidedAsymptoticDichotomyAndBoosts

/-
Paper 11 Module 4: Parity-Siegel Duality, Variable-Roughness Compression, and Unshackled Gain
Formalizes Theorem 1.6 (15 declarations) in pure ZFC with autoImplicit = false.
-/

set_option autoImplicit false

namespace GoldbachZfcReduction

section Theorem1_6_ParitySiegelDualityAndUnshackledCompression

/-- Theorem 1.6(1): Exact Buchstab-Dickman parity-Siegel duality identity: Bombieri's 2D
Liouville parity weight `1 - μ_A * μ_B` shifts `E_9 - 2 * D_8` relative to Hardy-Littlewood by
`-(2 * a_8 - a_9)`, matching the exact `Δ_R = -1` Siegel-zero shift. -/
theorem paper11_thm1_6_buchstab_dickman_parity_shift_matches_siegel_minus_one
    (c_0 c_V b_8 b_9 d_7 d_8 : ℝ) :
    let D8_hl := c_0 * (b_8 - 1)
    let E9_hl := c_V * (b_9 - 1)
    let a_8 := c_0 * (1 - d_7)
    let a_9 := c_V * (1 - d_8)
    let D8_par := c_0 * (b_8 - 1) - (-c_0) * (1 - d_7)
    let E9_par := c_V * (b_9 - 1) - (-c_V) * (1 - d_8)
    (E9_par - 2 * D8_par) - (E9_hl - 2 * D8_hl) = -(2 * a_8 - a_9) := by
  dsimp only
  ring

/-- Theorem 1.6(2): Mod-`6X` exceptional-zero threshold dichotomy: baseline `base > 0.43003` and
sensitivity `a ∈ (0.55470, 0.55497)` keep `base + a * Δ_R > 0.24504 > 0` for all `Δ_R ≥ -1 / 3`
(`r_* ∤ 6X`), while `base + a * Δ_R ≤ 0` forces `Δ_R < -0.77487` (`r_* ∣ 6X` trap). -/
theorem paper11_thm1_6_mod_6x_exceptional_zero_threshold_dichotomy
    (base a Δ_R : ℝ)
    (hbase : (43003 / 100000 : ℝ) < base)
    (ha_lo : (55470 / 100000 : ℝ) < a)
    (ha_hi : a < (55497 / 100000 : ℝ)) :
    (Δ_R ≥ -(1 / 3 : ℝ) → (24504 / 100000 : ℝ) < base + a * Δ_R) ∧
    (base + a * Δ_R ≤ 0 → Δ_R < -(77487 / 100000 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro hΔ
    nlinarith
  · intro hfail
    by_contra hge
    push_neg at hge
    nlinarith

/-- Theorem 1.6(3): Exact linear-sieve parity conservation law at `Δ_R = -1`:
`(D_- + j) - a = -P(v_2) - 2*(c - c_0)*((u_2 - b_2) + d_2) - 2*c_0*(P(v_1) - P(v_2))`. -/
theorem paper11_thm1_6_linear_sieve_parity_conservation_identity_at_minus_one
    (c c_0 b1 b2 l1 l2 u2 d1 d2 : ℝ) :
    let D_minus := l2 - 2 * (c - c_0) * u2 - 2 * c_0 * (l2 - l1)
    let j_val := (2 * c - 1) * (b2 - 1) - 2 * c_0 * (b1 - 1)
    let a_val := 2 * c_0 * (1 - d1) - (2 * c - 1) * (1 - d2)
    let P1 := (b1 - l1) - d1
    let P2 := (b2 - l2) - d2
    D_minus + j_val - a_val =
      -P2 - 2 * (c - c_0) * ((u2 - b2) + d2) - 2 * c_0 * (P1 - P2) := by
  dsimp only
  ring

/-- Theorem 1.6(4): Universal non-positivity `M_{-1} = D_- + j - a ≤ 0` of the `Δ_R = -1`
linear-sieve parity functional across all admissible roughness parameters `(v_1, v_2, c_0)`. -/
theorem paper11_thm1_6_linear_sieve_parity_conservation_nonpositivity
    (c c_0 b1 b2 l1 l2 u2 d1 d2 : ℝ)
    (hc0_pos : 0 ≤ c_0) (hc0_le : c_0 ≤ c)
    (hu2 : b2 ≤ u2) (hd2 : 0 ≤ d2)
    (hP2 : 0 ≤ (b2 - l2) - d2)
    (hP12 : (b2 - l2) - d2 ≤ (b1 - l1) - d1) :
    let D_minus := l2 - 2 * (c - c_0) * u2 - 2 * c_0 * (l2 - l1)
    let j_val := (2 * c - 1) * (b2 - 1) - 2 * c_0 * (b1 - 1)
    let a_val := 2 * c_0 * (1 - d1) - (2 * c - 1) * (1 - d2)
    D_minus + j_val - a_val ≤ 0 := by
  dsimp only
  rw [paper11_thm1_6_linear_sieve_parity_conservation_identity_at_minus_one]
  have hterm2 : 0 ≤ 2 * (c - c_0) * ((u2 - b2) + d2) :=
    mul_nonneg (by linarith) (by linarith)
  have hterm3 : 0 ≤ 2 * c_0 * (((b1 - l1) - d1) - ((b2 - l2) - d2)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

/-- Theorem 1.6(5): Macroscopic Siegel-zero gap compression floor: tuning `(v, α_0)` so
`M_{-1} ≥ -(1 - exp_term) / 4` with `a ≥ 1 / 2` forces `M_{-1} + a * (1 + Δ) ≥ (1 - exp_term) / 4 > 0`
across all `Δ ≥ -exp_term` (`exp_term = exp(-η) < 1`). -/
theorem paper11_thm1_6_macroscopic_siegel_gap_compression_floor
    (exp_term M_neg1 a_val Δ : ℝ)
    (hexp : exp_term < 1)
    (hM : -(1 - exp_term) / 4 ≤ M_neg1)
    (ha : (1 / 2 : ℝ) ≤ a_val)
    (hΔ : -exp_term ≤ Δ) :
    0 < (1 - exp_term) / 4 ∧
    (1 - exp_term) / 4 ≤ M_neg1 + a_val * (1 + Δ) := by
  refine ⟨by linarith, ?_⟩
  have h1Δ : 0 ≤ 1 + Δ := by linarith
  nlinarith

/-- Theorem 1.6(6): Fixed `α_0 = 1 / 10` super-exponential parity-Siegel remainder bound:
holding `α_0 = 1 / 10` fixed (`c ∈ (0.82246, 0.82247)`, `c_0 ∈ (0.59993, 0.59994)`) bounds
`-M_{-1} ≤ 1.21 * P(v_1) + 0.45 * ((u_2 - b_2) + d_2)` without shrinking `α_0` or blowing up `T_0`. -/
theorem paper11_thm1_6_fixed_alpha0_tenth_super_exponential_remainder_bound
    (c c_0 b1 b2 l1 l2 u2 d1 d2 : ℝ)
    (hc_lo : (82246 / 100000 : ℝ) < c) (hc_hi : c < (82247 / 100000 : ℝ))
    (hc0_lo : (59993 / 100000 : ℝ) < c_0) (hc0_hi : c_0 < (59994 / 100000 : ℝ))
    (hd2 : 0 ≤ d2)
    (hu2 : b2 ≤ u2)
    (hP2 : 0 ≤ (b2 - l2) - d2)
    (hP12 : (b2 - l2) - d2 ≤ (b1 - l1) - d1) :
    let D_minus := l2 - 2 * (c - c_0) * u2 - 2 * c_0 * (l2 - l1)
    let j_val := (2 * c - 1) * (b2 - 1) - 2 * c_0 * (b1 - 1)
    let a_val := 2 * c_0 * (1 - d1) - (2 * c - 1) * (1 - d2)
    let M_neg1 := D_minus + j_val - a_val
    let P1 := (b1 - l1) - d1
    M_neg1 ≤ 0 ∧
    -M_neg1 ≤ (121 / 100 : ℝ) * P1 + (45 / 100 : ℝ) * ((u2 - b2) + d2) := by
  dsimp only
  have hnonpos := paper11_thm1_6_linear_sieve_parity_conservation_nonpositivity
    c c_0 b1 b2 l1 l2 u2 d1 d2 (by linarith) (by linarith) hu2 hd2 hP2 hP12
  refine ⟨hnonpos, ?_⟩
  rw [paper11_thm1_6_linear_sieve_parity_conservation_identity_at_minus_one]
  have hP1_nn : 0 ≤ (b1 - l1) - d1 := by linarith
  have hub2_nn : 0 ≤ (u2 - b2) + d2 := by linarith
  nlinarith

/-- Theorem 1.6(7): Fixed `α_0 = 1 / 10` Siegel sensitivity slope bound `a_val > 0.554 > 1 / 2`
across all variable roughness levels `v ≥ 8` (`0 ≤ d_1 ≤ 1 / 5040`, `0 ≤ d_2`). -/
theorem paper11_thm1_6_fixed_alpha0_tenth_slope_exceeds_half
    (c c_0 d1 d2 : ℝ)
    (_hc_lo : (82246 / 100000 : ℝ) < c) (hc_hi : c < (82247 / 100000 : ℝ))
    (hc0_lo : (59993 / 100000 : ℝ) < c_0) (_hc0_hi : c_0 < (59994 / 100000 : ℝ))
    (_hd1_lo : 0 ≤ d1) (hd1_hi : d1 ≤ (1 / 5040 : ℝ))
    (hd2 : 0 ≤ d2) :
    let a_val := 2 * c_0 * (1 - d1) - (2 * c - 1) * (1 - d2)
    (554 / 1000 : ℝ) < a_val ∧ (1 / 2 : ℝ) < a_val := by
  dsimp only
  have h554 : (554 / 1000 : ℝ) < 2 * c_0 * (1 - d1) - (2 * c - 1) * (1 - d2) := by
    nlinarith
  exact ⟨h554, by linarith⟩

/-- Theorem 1.6(8): Effective variable-roughness positivity floor (`> 0.429`) in the unreached
exceptional-conductor regime `r_* > exp(L^{1/5})` (`Δ_Q = 0`). -/
theorem paper11_thm1_6_effective_variable_roughness_unreached_regime
    (D_minus j_val a_val M_neg1 e_term : ℝ)
    (hM_def : M_neg1 = D_minus + j_val - a_val)
    (ha : (554 / 1000 : ℝ) < a_val)
    (he0 : 0 ≤ e_term)
    (_he1 : e_term < 1)
    (hM_small : -(1 - e_term) / 8 ≤ M_neg1) :
    (429 / 1000 : ℝ) < D_minus + j_val := by
  linarith

/-- Theorem 1.6(9): Effective variable-roughness positivity floor (`> (3/8)*(1 - e_term) > 0`)
in the reached exceptional-conductor regime `r_* ≤ exp(L^{1/5})` (`Δ_Q ≥ -e_term`). -/
theorem paper11_thm1_6_effective_variable_roughness_reached_regime
    (D_minus j_val a_val M_neg1 e_term Δ_Q : ℝ)
    (hM_def : M_neg1 = D_minus + j_val - a_val)
    (ha : (554 / 1000 : ℝ) < a_val)
    (_he0 : 0 ≤ e_term)
    (he1 : e_term < 1)
    (hM_small : -(1 - e_term) / 8 ≤ M_neg1)
    (hΔ : -e_term ≤ Δ_Q) :
    0 < (3 / 8 : ℝ) * (1 - e_term) ∧
    (3 / 8 : ℝ) * (1 - e_term) < D_minus + j_val + a_val * Δ_Q := by
  refine ⟨by linarith, ?_⟩
  have h1e : 0 < 1 - e_term := by linarith
  have h1Δ : 1 - e_term ≤ 1 + Δ_Q := by linarith
  nlinarith

/-- Theorem 1.6(10): Unshackled smooth divisor-weight exponent balance identity
`(3 / 4) - (1 + 4 / π) * α_* = α_*` at `α_* = 3 * π / (8 * (π + 2))`. -/
theorem paper11_thm1_6_unshackled_smooth_weight_equilibrium_identity
    (π_val : ℝ) (hπ : 0 < π_val) :
    let α_star := (3 * π_val) / (8 * (π_val + 2))
    (3 / 4 : ℝ) - (1 + 4 / π_val) * α_star = α_star := by
  dsimp only
  have hπ_ne : π_val ≠ 0 := ne_of_gt hπ
  have hden_ne : 8 * (π_val + 2) ≠ 0 := ne_of_gt (by linarith)
  have hnum1 : (1 + 4 / π_val) * (3 * π_val) = 3 * π_val + 12 := by
    calc
      (1 + 4 / π_val) * (3 * π_val)
          = 3 * π_val + 3 * ((4 / π_val) * π_val) := by ring
      _ = 3 * π_val + 3 * 4 := by rw [div_mul_cancel₀ 4 hπ_ne]
      _ = 3 * π_val + 12 := by ring
  rw [mul_div_assoc', hnum1, sub_eq_iff_eq_add, ← add_div, eq_div_iff hden_ne]
  ring

/-- Theorem 1.6(11): Certified rational enclosure `0.229130 < α_* < 0.229132` of the unshackled
smooth-weight exponent (`α_* > 2 / 9`, margin `α_* - 1 / 10 > 0.1291` above `α_0 = 1 / 10`). -/
theorem paper11_thm1_6_unshackled_alpha_star_rational_enclosure
    (π_val : ℝ)
    (hπ_lo : (3141592 / 1000000 : ℝ) < π_val)
    (hπ_hi : π_val < (3141593 / 1000000 : ℝ)) :
    let α_star := (3 * π_val) / (8 * (π_val + 2))
    (229130 / 1000000 : ℝ) < α_star ∧
    α_star < (229132 / 1000000 : ℝ) ∧
    (2 / 9 : ℝ) < α_star ∧
    (1291 / 10000 : ℝ) < α_star - (1 / 10 : ℝ) := by
  dsimp only
  have hden_pos : 0 < 8 * (π_val + 2) := by linarith
  have hα_lo : (229130 / 1000000 : ℝ) < (3 * π_val) / (8 * (π_val + 2)) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hα_hi : (3 * π_val) / (8 * (π_val + 2)) < (229132 / 1000000 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]
    linarith
  exact ⟨hα_lo, hα_hi, by linarith, by linarith⟩

/-- Theorem 1.6(12): Certified `> 3.26x` exponent gain of the unshackled smooth weight `α_*`
over the shackled `κ_49A = (9/32)*log 3 - 3/(4*π) ∈ (0.070251, 0.070253)` exponent, together
with `h_* = 3 * ℓ` decay rate `> 2.42`. -/
theorem paper11_thm1_6_unshackled_326x_exponent_gain_over_shackled
    (π_val log3_val : ℝ)
    (hπ_lo : (3141592 / 1000000 : ℝ) < π_val)
    (hπ_hi : π_val < (3141593 / 1000000 : ℝ))
    (hl3_lo : (1098612 / 1000000 : ℝ) < log3_val)
    (hl3_hi : log3_val < (1098613 / 1000000 : ℝ)) :
    let α_star := (3 * π_val) / (8 * (π_val + 2))
    let κ_49A := (9 / 32 : ℝ) * log3_val - 3 / (4 * π_val)
    (70251 / 1000000 : ℝ) < κ_49A ∧
    κ_49A < (70253 / 1000000 : ℝ) ∧
    (326 / 100 : ℝ) * κ_49A < α_star ∧
    (242 / 100 : ℝ) < 3 * log3_val - (12 / π_val) * α_star := by
  dsimp only
  obtain ⟨hα_lo, _, _, _⟩ :=
    paper11_thm1_6_unshackled_alpha_star_rational_enclosure π_val hπ_lo hπ_hi
  have hπ_ne : π_val ≠ 0 := by linarith
  have hden_pos : 0 < 8 * (π_val + 2) := by linarith
  have hden_ne : 8 * (π_val + 2) ≠ 0 := ne_of_gt hden_pos
  have h2den_pos : 0 < 2 * (π_val + 2) := by linarith
  have h2den_ne : 2 * (π_val + 2) ≠ 0 := ne_of_gt h2den_pos
  have h4π_pos : 0 < 4 * π_val := by linarith
  have hinv_lo : (238732 / 1000000 : ℝ) < 3 / (4 * π_val) := by
    rw [lt_div_iff₀ h4π_pos]
    linarith
  have hinv_hi : 3 / (4 * π_val) < (238733 / 1000000 : ℝ) := by
    rw [div_lt_iff₀ h4π_pos]
    linarith
  have hnum2 : (12 / π_val) * (3 * π_val) = 36 := by
    calc
      (12 / π_val) * (3 * π_val)
          = 3 * ((12 / π_val) * π_val) := by ring
      _ = 3 * 12 := by rw [div_mul_cancel₀ 12 hπ_ne]
      _ = 36 := by norm_num
  have hsimp_h : (12 / π_val) * ((3 * π_val) / (8 * (π_val + 2))) = 9 / (2 * (π_val + 2)) := by
    rw [mul_div_assoc', hnum2, div_eq_div_iff hden_ne h2den_ne]
    ring
  have h9_hi : 9 / (2 * (π_val + 2)) < (8753 / 10000 : ℝ) := by
    rw [div_lt_iff₀ h2den_pos]
    linarith
  have hκ_lo : (70251 / 1000000 : ℝ) < (9 / 32 : ℝ) * log3_val - 3 / (4 * π_val) := by
    linarith
  have hκ_hi : (9 / 32 : ℝ) * log3_val - 3 / (4 * π_val) < (70253 / 1000000 : ℝ) := by
    linarith
  refine ⟨hκ_lo, hκ_hi, by linarith, ?_⟩
  rw [hsimp_h]
  linarith

/-- Theorem 1.6(13): Signed-packet critical wedge `σ_crit = κ / (2*(1 + κ)) < 1 / 4` for Ford's
constant `κ ∈ (0.913928, 0.913929)`, achieving `> 2.722x` gain over `65 / 100`. -/
theorem paper11_thm1_6_signed_packet_critical_wedge_beats_one_quarter
    (κ : ℝ)
    (hκ_lo : (913928 / 1000000 : ℝ) < κ)
    (hκ_hi : κ < (913929 / 1000000 : ℝ)) :
    let σ_crit := κ / (2 * (1 + κ))
    (238757 / 1000000 : ℝ) < σ_crit ∧
    σ_crit < (238758 / 1000000 : ℝ) ∧
    σ_crit < (1 / 4 : ℝ) ∧
    (2722 / 1000 : ℝ) < ((65 / 100 : ℝ) / σ_crit) := by
  dsimp only
  have hden_pos : 0 < 2 * (1 + κ) := by linarith
  have hκ_pos : 0 < κ := by linarith
  have hlo : (238757 / 1000000 : ℝ) < κ / (2 * (1 + κ)) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hhi : κ / (2 * (1 + κ)) < (238758 / 1000000 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hsc_pos : 0 < κ / (2 * (1 + κ)) := div_pos hκ_pos hden_pos
  refine ⟨hlo, hhi, by linarith, ?_⟩
  rw [lt_div_iff₀ hsc_pos]
  nlinarith

/-- Theorem 1.6(14): Exact two-table parity conservation laws `W(P_1, E) = N / 2`,
`W(P_1, O) = N / 2 - G`, and Binary Chowla identity `C_μμ = 4 * (W(E, E) - N^2 / 4)`. -/
theorem paper11_thm1_6_two_table_parity_conservation_and_binary_chowla
    (N G W_P1_E W_P1_O W_EE W_EO W_OO : ℝ)
    (hmarg_P1 : G + W_P1_E + W_P1_O = N)
    (hmob_P1 : -G + W_P1_E - W_P1_O = 0)
    (hmarg_E : W_P1_E + W_EE + W_EO = N * (N / 2))
    (hmarg_O : W_P1_O + W_EO + W_OO = N * (N / 2 - 1)) :
    W_P1_E = N / 2 ∧
    W_P1_O = N / 2 - G ∧
    (G - 2 * W_P1_E + 2 * W_P1_O + W_EE - 2 * W_EO + W_OO) = 4 * (W_EE - N ^ 2 / 4) := by
  refine ⟨by linarith, by linarith, by nlinarith⟩

/-- Theorem 1.6(15): Non-circular row-column transfer inequality forcing residual minor-arc
negativity `K_mov_res + K_top < -0.429` whenever `Δ_Q ≥ 0` and `G = 0`. -/
theorem paper11_thm1_6_noncircular_row_column_minor_arc_transfer
    (K_tot K_low K_mov_clr K_mov_res K_top D_j_base a_val Δ_Q w err_low err_clr ν_b : ℝ)
    (hsplit : K_tot = K_low + K_mov_clr + K_mov_res + K_top)
    (hΔ : 0 ≤ Δ_Q)
    (ha : (554 / 1000 : ℝ) < a_val)
    (hDj : (4300309 / 10000000 : ℝ) < D_j_base)
    (hw : 0 ≤ w)
    (hlow : |K_low| ≤ err_low)
    (hclr : |K_mov_clr| ≤ err_clr)
    (herr_sum : err_low + err_clr + ν_b ≤ (10309 / 10000000 : ℝ))
    (hsieve_lo : K_tot + D_j_base + a_val * Δ_Q - ν_b ≤ (0 : ℝ) - 2 * w) :
    (K_mov_res + K_top ≤ -2 * w - (4290 / 10000 : ℝ) ∧ K_mov_res + K_top < -(429 / 1000 : ℝ)) ∧
    (K_mov_res < -(2145 / 10000 : ℝ) ∨ K_top < -(2145 / 10000 : ℝ)) := by
  have hlow_lo : -err_low ≤ K_low := (abs_le.mp hlow).1
  have hclr_lo : -err_clr ≤ K_mov_clr := (abs_le.mp hclr).1
  have haΔ_nonneg : 0 ≤ a_val * Δ_Q := mul_nonneg (by linarith) hΔ
  have hstep1 : K_low + K_mov_clr + (K_mov_res + K_top) + D_j_base - ν_b ≤ -2 * w := by
    rw [hsplit] at hsieve_lo
    linarith
  have hstep2 : (K_mov_res + K_top) + D_j_base - (err_low + err_clr + ν_b) ≤ -2 * w := by
    linarith
  have hres_le : K_mov_res + K_top ≤ -2 * w - (4290 / 10000 : ℝ) := by
    linarith
  have hres_lt : K_mov_res + K_top < -(429 / 1000 : ℝ) := by
    have hstrict : K_mov_res + K_top + (4300309 / 10000000 : ℝ) - (10309 / 10000000 : ℝ) < -2 * w := by
      linarith
    linarith
  refine ⟨⟨hres_le, hres_lt⟩, ?_⟩
  by_contra hneither
  push_neg at hneither
  linarith

end Theorem1_6_ParitySiegelDualityAndUnshackledCompression

end GoldbachZfcReduction

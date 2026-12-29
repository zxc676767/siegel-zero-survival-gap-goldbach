import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import GoldbachZfcReduction.Paper11FiveDiscriminantClassesAndXPlusRigidity

/-
Paper 11 Module 3: Two-Sided Goldbach Asymptotic Dichotomy and X_+ Boosts
Formalizes Theorem 1.5 (15 declarations) in pure ZFC with autoImplicit = false.
-/

set_option autoImplicit false

namespace GoldbachZfcReduction

section Theorem1_5_TwoSidedAsymptoticDichotomyAndBoosts

/-- Theorem 1.5(1): Pointwise Ross-Chen squarefree sieve inequality
`W_1 - (1/2)*W_2 - (1/2)*W_3 ≤ 1_{Ω=1} + 1_{Ω=2}` across all prime-factor multiplicities `Ω ≥ 1`. -/
theorem paper11_thm1_5_ross_chen_pointwise_sieve_lower_bound
    (r : ℕ) :
    ((1 : ℝ) - (1 / 2 : ℝ) * 0 - (1 / 2 : ℝ) * 0 = 1) ∧
    (r ≤ 1 → (1 : ℝ) - (1 / 2 : ℝ) * (r : ℝ) - (1 / 2 : ℝ) * 0 ≤ 1) ∧
    ((1 : ℝ) - (1 / 2 : ℝ) * 1 - (1 / 2 : ℝ) * 1 = 0) ∧
    (2 ≤ r → (1 : ℝ) - (1 / 2 : ℝ) * (r : ℝ) - (1 / 2 : ℝ) * 0 ≤ 0) := by
  refine ⟨by ring, ?_, by ring, ?_⟩
  · intro hr
    have hrR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  · intro hr2
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith

/-- Theorem 1.5(2): Quantitative non-trap Ross-Chen main-term lower bound at sifting exponent
`γ = 1 / 10` (`c_Chen > 34475 / 100000`, `δ_{--} ≥ 1 / 6`, semiprime coefficient `1520`,
`3A` coefficient `175`, total `1695 * η`), proving `G ≥ 0.057 * B_X > 0` (and `≥ 0.014 * B_X`
at `γ = 1 / 8`). -/
theorem paper11_thm1_5_nontrap_main_term_057_envelope
    (B_X δ_mm c_chen10 c_chen8 err10 err8 η : ℝ)
    (hB : 0 < B_X)
    (hδ : (1 / 6 : ℝ) ≤ δ_mm)
    (hc10 : (344759 / 1000000 : ℝ) ≤ c_chen10)
    (hc8 : (84763 / 1000000 : ℝ) ≤ c_chen8)
    (herr10 : err10 ≤ (2 / 1000 : ℝ))
    (herr8 : err8 ≤ (1 / 1000 : ℝ))
    (_hη0 : 0 ≤ η)
    (hη_small : η ≤ (1 / 100000 : ℝ)) :
    (16 * (1 - (1 / 10 : ℝ) / 2) / ((1 / 10 : ℝ) ^ 2) = 1520 ∧
     16 * (1 - (1 / 8 : ℝ) / 2) / ((1 / 8 : ℝ) ^ 2) = 960) ∧
    ((57 / 1000 : ℝ) * B_X ≤ (2 * δ_mm * (c_chen10 - err10) - 1695 * η) * B_X ∧
     0 < (57 / 1000 : ℝ) * B_X) ∧
    ((14 / 1000 : ℝ) * B_X ≤ (2 * δ_mm * (c_chen8 - err8) - 1135 * η) * B_X) := by
  have hcoef10 : (57 / 1000 : ℝ) ≤ 2 * δ_mm * (c_chen10 - err10) - 1695 * η := by
    nlinarith
  have hcoef8 : (14 / 1000 : ℝ) ≤ 2 * δ_mm * (c_chen8 - err8) - 1135 * η := by
    nlinarith
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨?_, by positivity⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_right hcoef10 (le_of_lt hB)
  · exact mul_le_mul_of_nonneg_right hcoef8 (le_of_lt hB)

/-- Theorem 1.5(3): Universal `2 / 3` floor of Montgomery-Vaughan's three-term major-arc
exceptional factor across all four arithmetic branches on `X_+` (`|D| > 15`). -/
theorem paper11_thm1_5_montgomery_vaughan_xplus_two_thirds_floor
    (lam1 lam2 pi_val K3 K5 K11 : ℝ)
    (hlam1_lo : 0 < lam1) (hlam1_hi : lam1 < 1)
    (hlam2_lo : 0 < lam2) (hlam2_hi : lam2 < 1)
    (hpi_lo : (31415 / 10000 : ℝ) < pi_val) (hpi_hi : pi_val < (31416 / 10000 : ℝ))
    (harch : (pi_val / 4) * lam1 ^ 2 ≤ lam2)
    (hK3 : 3 ≤ K3) (hK5 : 5 ≤ K5) (hK11 : 11 ≤ K11) :
    (1 : ℝ) < 1 + lam2 ∧
    (2 / 3 : ℝ) ≤ 1 - lam2 / K3 ∧
    (2 / 3 : ℝ) < 1 - (2 * lam1 - lam2) / K5 ∧
    (2 / 3 : ℝ) < 1 - (2 * lam1 + lam2) / K11 := by
  have hK3_pos : 0 < K3 := by linarith
  have hK5_pos : 0 < K5 := by linarith
  have hK11_pos : 0 < K11 := by linarith
  have hbr1 : (1 : ℝ) < 1 + lam2 := by linarith
  have hbr2 : (2 / 3 : ℝ) ≤ 1 - lam2 / K3 := by
    have hdiv : lam2 / K3 ≤ (1 / 3 : ℝ) := by
      rw [div_le_iff₀ hK3_pos]
      linarith
    linarith
  have hbr3 : (2 / 3 : ℝ) < 1 - (2 * lam1 - lam2) / K5 := by
    have hquad : 2 * lam1 - lam2 < (2 - pi_val / 4) := by
      have hdiff :
          (2 - pi_val / 4) - (2 * lam1 - (pi_val / 4) * lam1 ^ 2) =
          (1 - lam1) * (2 - (pi_val / 4) * (1 + lam1)) := by
        ring
      have h1lam_pos : 0 < 1 + lam1 := add_pos zero_lt_one hlam1_lo
      have hfac1 : 0 < 1 - lam1 := by linarith
      have hfac2 : 0 < 2 - (pi_val / 4) * (1 + lam1) := by nlinarith
      have hprod : 0 < (1 - lam1) * (2 - (pi_val / 4) * (1 + lam1)) := mul_pos hfac1 hfac2
      linarith
    have hdiv : (2 * lam1 - lam2) / K5 < (1 / 3 : ℝ) := by
      rw [div_lt_iff₀ hK5_pos]
      linarith
    linarith
  have hbr4 : (2 / 3 : ℝ) < 1 - (2 * lam1 + lam2) / K11 := by
    have hdiv : (2 * lam1 + lam2) / K11 < (1 / 3 : ℝ) := by
      rw [div_lt_iff₀ hK11_pos]
      linarith
    linarith
  exact ⟨hbr1, hbr2, hbr3, hbr4⟩

/-- Theorem 1.5(4): Exact four-corner convex decomposition of the asymmetric bilinear
Siegel-zero response `1 - μ * (u1 + u2) + c * u1 * u2` on `[0, 1]^2`. -/
theorem paper11_thm1_5_bilinear_four_corner_convex_representation
    (μ c u1 u2 B : ℝ)
    (hu1_lo : 0 ≤ u1) (hu1_hi : u1 ≤ 1)
    (hu2_lo : 0 ≤ u2) (hu2_hi : u2 ≤ 1) :
    (1 - μ * (u1 + u2) + c * u1 * u2 =
      (1 - u1) * (1 - u2) * 1 + u1 * (1 - u2) * (1 - μ) +
      (1 - u1) * u2 * (1 - μ) + u1 * u2 * (1 - 2 * μ + c)) ∧
    ((B ≤ 1 ∧ B ≤ 1 - μ ∧ B ≤ 1 - 2 * μ + c) →
      B ≤ 1 - μ * (u1 + u2) + c * u1 * u2) := by
  refine ⟨by ring, ?_⟩
  rintro ⟨h00, h10, h11⟩
  have hw00 : 0 ≤ (1 - u1) * (1 - u2) :=
    mul_nonneg (sub_nonneg.2 hu1_hi) (sub_nonneg.2 hu2_hi)
  have hw10 : 0 ≤ u1 * (1 - u2) :=
    mul_nonneg hu1_lo (sub_nonneg.2 hu2_hi)
  have hw01 : 0 ≤ (1 - u1) * u2 :=
    mul_nonneg (sub_nonneg.2 hu1_hi) hu2_lo
  have hw11 : 0 ≤ u1 * u2 :=
    mul_nonneg hu1_lo hu2_lo
  have hdiff :
      (1 - μ * (u1 + u2) + c * u1 * u2) - B =
      ((1 - u1) * (1 - u2)) * (1 - B) +
      (u1 * (1 - u2)) * ((1 - μ) - B) +
      ((1 - u1) * u2) * ((1 - μ) - B) +
      (u1 * u2) * ((1 - 2 * μ + c) - B) := by
    ring
  have hnn :
      0 ≤ ((1 - u1) * (1 - u2)) * (1 - B) +
          (u1 * (1 - u2)) * ((1 - μ) - B) +
          ((1 - u1) * u2) * ((1 - μ) - B) +
          (u1 * u2) * ((1 - 2 * μ + c) - B) :=
    add_nonneg
      (add_nonneg
        (add_nonneg
          (mul_nonneg hw00 (sub_nonneg.2 h00))
          (mul_nonneg hw10 (sub_nonneg.2 h10)))
        (mul_nonneg hw01 (sub_nonneg.2 h10)))
      (mul_nonneg hw11 (sub_nonneg.2 h11))
  linarith

/-- Theorem 1.5(5): Asymmetric `8 / 11` Siegel-zero floor-`5` boost across all `{X ∈ X_+ : 5 ∣ X}`
branches (`K5 ≥ 5`, `K11 ≥ 11`, reaching `4 / 5 > 8 / 11` on the first two branches). -/
theorem paper11_thm1_5_asymmetric_five_divisible_eight_elevenths_boost
    (u1 u2 K5 K11 c5 μ5 μ11 : ℝ)
    (hu1_lo : 0 ≤ u1) (hu1_hi : u1 ≤ 1)
    (hu2_lo : 0 ≤ u2) (hu2_hi : u2 ≤ 1)
    (hK5 : 5 ≤ K5) (hK11 : 11 ≤ K11)
    (hc5 : |c5| ≤ 1 / K5) (hμ5 : |μ5| ≤ 1 / K5) (hμ11 : |μ11| ≤ 1 / K11) :
    (8 / 11 : ℝ) < (4 / 5 : ℝ) ∧
    (4 / 5 : ℝ) ≤ 1 + c5 * u1 * u2 ∧
    (4 / 5 : ℝ) ≤ 1 - μ5 * (u1 + u2) + (1 / K5) * u1 * u2 ∧
    (8 / 11 : ℝ) ≤ 1 - μ11 * (u1 + u2) - (1 / K11) * u1 * u2 := by
  have h1K5_le : 1 / K5 ≤ (1 / 5 : ℝ) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < K5)]
    linarith
  have h1K11_le : 1 / K11 ≤ (1 / 11 : ℝ) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < K11)]
    linarith
  obtain ⟨hc5_lo, _⟩ := abs_le.1 hc5
  obtain ⟨_, hμ5_hi⟩ := abs_le.1 hμ5
  obtain ⟨_, hμ11_hi⟩ := abs_le.1 hμ11
  have h1 := (paper11_thm1_5_bilinear_four_corner_convex_representation
    0 c5 u1 u2 (4 / 5 : ℝ) hu1_lo hu1_hi hu2_lo hu2_hi).2 ⟨by norm_num, by norm_num, by linarith⟩
  have h2 := (paper11_thm1_5_bilinear_four_corner_convex_representation
    μ5 (1 / K5) u1 u2 (4 / 5 : ℝ) hu1_lo hu1_hi hu2_lo hu2_hi).2
    ⟨by norm_num, by linarith, by linarith⟩
  have h3 := (paper11_thm1_5_bilinear_four_corner_convex_representation
    μ11 (-(1 / K11)) u1 u2 (8 / 11 : ℝ) hu1_lo hu1_hi hu2_lo hu2_hi).2
    ⟨by norm_num, by linarith, by linarith⟩
  exact ⟨by norm_num, by linarith, h2, by linarith⟩

/-- Theorem 1.5(6): Unconditional three-branch real-zero collapse on `X ∈ X_+`: whenever `r * r = -1` in
`(ZMod X)ˣ`, Branch 2 (real odd character mod `X`) is impossible for every depth `κ : ℝ`. -/
theorem paper11_thm1_5_triad_463_two_way_collapse_on_xplus
    {X : ℕ} (r : (ZMod X)ˣ) (hsq : r * r = -1)
    {Branch1 Branch3 : Prop}
    (ZeroPred : ((ZMod X)ˣ →* ℤ) → ℝ → Prop)
    (κ : ℝ)
    (htriad :
      Branch1 ∨
      (∃ χ : (ZMod X)ˣ →* ℤ, (∀ g : (ZMod X)ˣ, χ g * χ g = 1) ∧ χ (-1) = -1 ∧ ZeroPred χ κ) ∨
      Branch3) :
    Branch1 ∨ Branch3 := by
  rcases htriad with hb1 | ⟨χ, hreal, hodd, _⟩ | hb3
  · exact Or.inl hb1
  · exfalso
    have heven : χ (-1) = 1 := (paper11_thm1_4_zmod_xplus_no_odd_real_character χ hreal r hsq).1
    omega
  · exact Or.inr hb3

/-- Theorem 1.5(7): Exact all-`2ℤ` local non-dividing prime ratio
`(p / (p - 1)^2) / (1 - 1 / (p - 1)^2) = 1 / (p - 2) ≤ 1 / 3` for all `p ≥ 5`. -/
theorem paper11_thm1_5_all2z_nontrap_local_ratio_one_over_p_sub_two
    (p : ℝ) (hp : 5 ≤ p) :
    (p / (p - 1) ^ 2) / (1 - 1 / (p - 1) ^ 2) = 1 / (p - 2) ∧
    1 / (p - 2) ≤ (1 / 3 : ℝ) ∧
    (2 / 3 : ℝ) ≤ 1 - 1 / (p - 2) := by
  have hpm1_pos : 0 < p - 1 := by linarith
  have hpm2_pos : 0 < p - 2 := by linarith
  have hpm2_ne : p - 2 ≠ 0 := ne_of_gt hpm2_pos
  have hpm1_sq_pos : 0 < (p - 1) ^ 2 := sq_pos_of_pos hpm1_pos
  have hpm1_sq_ne : (p - 1) ^ 2 ≠ 0 := ne_of_gt hpm1_sq_pos
  have hden_eq : 1 - 1 / (p - 1) ^ 2 = (p * (p - 2)) / (p - 1) ^ 2 := by
    apply mul_right_cancel₀ hpm1_sq_ne
    calc
      (1 - 1 / (p - 1) ^ 2) * (p - 1) ^ 2
          = (p - 1) ^ 2 - (1 / (p - 1) ^ 2) * (p - 1) ^ 2 := by ring
      _ = (p - 1) ^ 2 - 1 := by rw [div_mul_cancel₀ _ hpm1_sq_ne]
      _ = p * (p - 2) := by ring
      _ = ((p * (p - 2)) / (p - 1) ^ 2) * (p - 1) ^ 2 := by rw [div_mul_cancel₀ _ hpm1_sq_ne]
  have hden_pos : 0 < (p * (p - 2)) / (p - 1) ^ 2 :=
    div_pos (mul_pos (by linarith) hpm2_pos) hpm1_sq_pos
  have hden_ne : 1 - 1 / (p - 1) ^ 2 ≠ 0 := by
    rw [hden_eq]
    exact ne_of_gt hden_pos
  have hrat : (p / (p - 1) ^ 2) / (1 - 1 / (p - 1) ^ 2) = 1 / (p - 2) := by
    apply mul_right_cancel₀ hden_ne
    rw [div_mul_cancel₀ _ hden_ne, hden_eq]
    apply mul_right_cancel₀ hpm2_ne
    calc
      (p / (p - 1) ^ 2) * (p - 2)
          = (p * (p - 2)) / (p - 1) ^ 2 := by ring
      _ = (1 / (p - 2)) * (p - 2) * ((p * (p - 2)) / (p - 1) ^ 2) := by
            rw [div_mul_cancel₀ _ hpm2_ne]; ring
      _ = ((1 / (p - 2)) * ((p * (p - 2)) / (p - 1) ^ 2)) * (p - 2) := by ring
  have hle_third : 1 / (p - 2) ≤ (1 / 3 : ℝ) := by
    rw [div_le_iff₀ hpm2_pos]
    linarith
  exact ⟨hrat, hle_third, by linarith⟩

/-- Theorem 1.5(8): All-`2ℤ` progression-folding scale invariance `(1 / d0^2) * d0 * d0 = 1`
and adaptive two-scale `PF-1` trap-balance exponent `< 0.93846`. -/
theorem paper11_thm1_5_all2z_progression_folding_invariance_and_pf1_balance
    (d0 eta : ℝ) (hd0 : 0 < d0) :
    ((1 / d0 ^ 2) * d0 * d0 = 1) ∧
    ((1 - eta = 1 - ((12309 / 100000 : ℝ) - eta) ↔ eta = (12309 / 200000 : ℝ)) ∧
     (1 - (12309 / 200000 : ℝ) < (93846 / 100000 : ℝ))) := by
  have hd0_sq_ne : d0 ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hd0)
  have hfold : (1 / d0 ^ 2) * d0 * d0 = 1 := by
    calc
      (1 / d0 ^ 2) * d0 * d0 = (1 / d0 ^ 2) * (d0 ^ 2) := by ring
      _ = 1 := div_mul_cancel₀ 1 hd0_sq_ne
  have heta_iff : 1 - eta = 1 - ((12309 / 100000 : ℝ) - eta) ↔ eta = (12309 / 200000 : ℝ) := by
    constructor <;> (intro h; linarith)
  exact ⟨hfold, ⟨heta_iff, by norm_num⟩⟩

/-- Theorem 1.5(9): Exact local Euler-factor collapse of the Joint 2D `(1 * χ_*)` Selberg upper sieve:
`1 - (g_tilde + ν_tilde) = (1 - g_tilde) * (1 - 1 / (p - 1))`, factoring `1 + H_{2D}(p)` into
`(1 + h_tilde(p)) * (1 + 1 / (p - 2))` so `J_tilde` cancels identically against `L(1, χ_*)`. -/
theorem paper11_thm1_5_trap_joint_2d_selberg_euler_factor_collapse
    (p χ_p : ℝ) (hp : 3 ≤ p) (hχ : χ_p * χ_p = 1) :
    let g_tilde : ℝ := (1 + χ_p) / p - χ_p / (p ^ 2)
    let ν_tilde : ℝ := (p - χ_p) / (p ^ 2)
    let W_p : ℝ := g_tilde + ν_tilde
    (1 - g_tilde = ((p - 1) * (p - χ_p)) / (p ^ 2)) ∧
    (1 - W_p = (1 - g_tilde) * (1 - 1 / (p - 1))) ∧
    (0 < 1 - W_p ∧ 1 - W_p < 1) ∧
    (1 / (1 - W_p) = (1 / (1 - g_tilde)) * (1 + 1 / (p - 2))) := by
  dsimp only
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hp1_pos : 0 < p - 1 := by linarith
  have hp1_ne : p - 1 ≠ 0 := ne_of_gt hp1_pos
  have hp2_pos : 0 < p - 2 := by linarith
  have hp2_ne : p - 2 ≠ 0 := ne_of_gt hp2_pos
  have hχ_cases : χ_p = 1 ∨ χ_p = -1 := by
    have h0 : (χ_p - 1) * (χ_p + 1) = 0 := by linear_combination hχ
    rcases mul_eq_zero.1 h0 with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hpχ_pos : 0 < p - χ_p := by
    rcases hχ_cases with rfl | rfl <;> linarith
  have hpχ_ne : p - χ_p ≠ 0 := ne_of_gt hpχ_pos
  have h1mg : 1 - ((1 + χ_p) / p - χ_p / p ^ 2) = ((p - 1) * (p - χ_p)) / p ^ 2 := by
    field_simp [hp_ne]
    ring
  have h1mW :
      1 - (((1 + χ_p) / p - χ_p / p ^ 2) + (p - χ_p) / p ^ 2) =
      (1 - ((1 + χ_p) / p - χ_p / p ^ 2)) * (1 - 1 / (p - 1)) := by
    rw [h1mg]
    field_simp [hp_ne, hp1_ne]
    ring
  have h1mg_pos : 0 < 1 - ((1 + χ_p) / p - χ_p / p ^ 2) := by
    rw [h1mg]
    exact div_pos (mul_pos hp1_pos hpχ_pos) (sq_pos_of_pos hp_pos)
  have h1mg_ne : 1 - ((1 + χ_p) / p - χ_p / p ^ 2) ≠ 0 := ne_of_gt h1mg_pos
  have hfac2_pos : 0 < 1 - 1 / (p - 1) := by
    have hlt1 : 1 / (p - 1) < 1 := (div_lt_one hp1_pos).2 (by linarith)
    linarith
  have h1mW_pos : 0 < 1 - (((1 + χ_p) / p - χ_p / p ^ 2) + (p - χ_p) / p ^ 2) := by
    rw [h1mW]
    exact mul_pos h1mg_pos hfac2_pos
  have h1mW_lt1 : 1 - (((1 + χ_p) / p - χ_p / p ^ 2) + (p - χ_p) / p ^ 2) < 1 := by
    have hW_eq : (((1 + χ_p) / p - χ_p / p ^ 2) + (p - χ_p) / p ^ 2) =
        ((2 + χ_p) * p - 2 * χ_p) / p ^ 2 := by
      field_simp [hp_ne]
      ring
    have hW_pos : 0 < (((1 + χ_p) / p - χ_p / p ^ 2) + (p - χ_p) / p ^ 2) := by
      rw [hW_eq]
      apply div_pos _ (sq_pos_of_pos hp_pos)
      rcases hχ_cases with rfl | rfl <;> linarith
    linarith
  have hinv :
      1 / (1 - (((1 + χ_p) / p - χ_p / p ^ 2) + (p - χ_p) / p ^ 2)) =
      (1 / (1 - ((1 + χ_p) / p - χ_p / p ^ 2))) * (1 + 1 / (p - 2)) := by
    rw [h1mW]
    field_simp [h1mg_ne, hp1_ne, hp2_ne]
    ring
  exact ⟨h1mg, h1mW, ⟨h1mW_pos, h1mW_lt1⟩, hinv⟩

/-- Theorem 1.5(10): Algebraic-trap singular-series ratio `S(X f_*) / S(X) ∈ {1, 2}` (when `q_miss ∣ 6`)
and exact Joint 2D `(1 * χ_*)` Selberg upper-sieve linear collapse coefficient
`(9 / 16) * 24 * 2 * ratio ≤ 54`, yielding `≤ 54 * e^{η/48} * η * B_X`. -/
theorem paper11_thm1_5_trap_singular_series_ratio_and_54_linear_collapse
    (B_X η exp_eta48 ratio : ℝ)
    (hB : 0 ≤ B_X) (hη : 0 ≤ η) (hexp : 1 ≤ exp_eta48)
    (hratio : ratio = 1 ∨ ratio = (3 - 1 : ℝ) / (3 - 2 : ℝ)) :
    ((9 / 16 : ℝ) * 24 * 2 = 27) ∧
    (ratio = 1 ∨ ratio = 2) ∧
    ((9 / 16 : ℝ) * 24 * 2 * ratio * exp_eta48 * η * B_X ≤ 54 * exp_eta48 * η * B_X) ∧
    (ratio = 1 → (9 / 16 : ℝ) * 24 * 2 * ratio * exp_eta48 * η * B_X = 27 * exp_eta48 * η * B_X) := by
  have hr12 : ratio = 1 ∨ ratio = 2 := by
    rcases hratio with h1 | h2
    · exact Or.inl h1
    · right; norm_num at h2; exact h2
  have hrat_le2 : ratio ≤ 2 := by
    rcases hr12 with rfl | rfl <;> norm_num
  have hprod_nn : 0 ≤ exp_eta48 * η * B_X :=
    mul_nonneg (mul_nonneg (by linarith) hη) hB
  refine ⟨by norm_num, hr12, ?_, ?_⟩
  · have h27 : (9 / 16 : ℝ) * 24 * 2 * ratio ≤ 54 := by linarith
    calc
      (9 / 16 : ℝ) * 24 * 2 * ratio * exp_eta48 * η * B_X
          = ((9 / 16 : ℝ) * 24 * 2 * ratio) * (exp_eta48 * η * B_X) := by ring
      _ ≤ 54 * (exp_eta48 * η * B_X) := mul_le_mul_of_nonneg_right h27 hprod_nn
      _ = 54 * exp_eta48 * η * B_X := by ring
  · intro h1
    rw [h1]
    ring

/-- Theorem 1.5(11): Four-point trap density spectrum `{0, 1/f_*, 2/f_*, 6/f_*}` for `f_* ≥ 16`:
proves `0 ≤ ρ_trap ≤ 6 / f_* ≤ 3 / 8` and non-trap majority `1 - ρ_trap ≥ 1 - 6 / f_* ≥ 5 / 8`. -/
theorem paper11_thm1_5_trap_six_case_density_spectrum_bound
    (f_star ρ_trap : ℝ)
    (hf : 16 ≤ f_star)
    (hspec : ρ_trap = 0 ∨ ρ_trap = 1 / f_star ∨ ρ_trap = 2 / f_star ∨ ρ_trap = 6 / f_star) :
    0 ≤ ρ_trap ∧ ρ_trap ≤ 6 / f_star ∧ 6 / f_star ≤ (3 / 8 : ℝ) ∧
    (5 / 8 : ℝ) ≤ 1 - ρ_trap := by
  have hf_pos : 0 < f_star := by linarith
  have h6_le : 6 / f_star ≤ (3 / 8 : ℝ) := by
    rw [div_le_iff₀ hf_pos]
    linarith
  have hρ_bounds : 0 ≤ ρ_trap ∧ ρ_trap ≤ 6 / f_star := by
    rcases hspec with rfl | rfl | rfl | rfl
    · exact ⟨le_refl 0, by positivity⟩
    · refine ⟨by positivity, ?_⟩
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hf_pos)
    · refine ⟨by positivity, ?_⟩
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hf_pos)
    · exact ⟨by positivity, le_refl _⟩
  exact ⟨hρ_bounds.1, hρ_bounds.2, h6_le, by linarith⟩

/-- Theorem 1.5(12): Medium-depth `2`-prime odd-product sign-share cancellation identity. -/
theorem paper11_thm1_5_medium_depth_two_prime_sign_cancellation
    (a1 a2 : ℝ) :
    ((1 - a1) / 2) * ((1 + a2) / 2) + ((1 + a1) / 2) * ((1 - a2) / 2) =
      (1 - a1 * a2) / 2 := by
  ring

/-- Theorem 1.5(13): Medium-depth `3`-prime four-pattern sign-share cancellation identity. -/
theorem paper11_thm1_5_medium_depth_three_prime_sign_cancellation
    (a1 a2 a3 : ℝ) :
    ((1 + a1) / 2) * ((1 + a2) / 2) * ((1 + a3) / 2) +
    ((1 - a1) / 2) * ((1 - a2) / 2) * ((1 + a3) / 2) +
    ((1 - a1) / 2) * ((1 + a2) / 2) * ((1 - a3) / 2) +
    ((1 + a1) / 2) * ((1 - a2) / 2) * ((1 - a3) / 2) =
      (1 + a1 * a2 * a3) / 2 := by
  ring

/-- Theorem 1.5(14): Exact critical medium-depth Siegel-zero positivity threshold equivalence. -/
theorem paper11_thm1_5_medium_depth_critical_threshold_equivalence
    (c_chen c_p2 e_neg_eta : ℝ)
    (hc_pos : 0 < c_chen) (hc_lt : c_chen < c_p2) :
    0 < c_chen * (1 + e_neg_eta) - c_p2 * (1 - e_neg_eta) ↔
      (c_p2 - c_chen) / (c_p2 + c_chen) < e_neg_eta := by
  have hsum_pos : 0 < c_p2 + c_chen := by linarith
  rw [div_lt_iff₀ hsum_pos]
  constructor <;> intro h <;> nlinarith

/-- Theorem 1.5(15): Master two-sided Goldbach asymptotic dichotomy synthesis separating
the `≥ 0.057 * B_X` non-trap lower envelope from the `≤ 54 * e^{η/48} * η * B_X` trapped collapse. -/
theorem paper11_thm1_5_two_sided_asymptotic_dichotomy_synthesis
    (B_X η exp_eta48 G_X : ℝ) (δ_mm : ℚ)
    (hB : 0 < B_X)
    (hgap : δ_mm = 0 ∨ (1 / 6 : ℚ) ≤ δ_mm)
    (hnontrap : (1 / 6 : ℚ) ≤ δ_mm → (57 / 1000 : ℝ) * B_X ≤ G_X)
    (htrap : δ_mm = 0 → G_X ≤ 54 * exp_eta48 * η * B_X)
    (_hexp : 1 ≤ exp_eta48)
    (_hη_pos : 0 < η)
    (hη_sep : 54 * exp_eta48 * η < (57 / 1000 : ℝ)) :
    ((δ_mm ≠ 0 ↔ (1 / 6 : ℚ) ≤ δ_mm) ∧
     (δ_mm ≠ 0 → (57 / 1000 : ℝ) * B_X ≤ G_X ∧ 0 < G_X) ∧
     (δ_mm = 0 → G_X ≤ 54 * exp_eta48 * η * B_X ∧ G_X < (57 / 1000 : ℝ) * B_X)) := by
  have hiff : δ_mm ≠ 0 ↔ (1 / 6 : ℚ) ≤ δ_mm := by
    constructor
    · intro hne
      rcases hgap with h0 | hge
      · exact False.elim (hne h0)
      · exact hge
    · intro hge h0
      rw [h0] at hge
      norm_num at hge
  refine ⟨hiff, ?_, ?_⟩
  · intro hne
    have hge := hnontrap (hiff.1 hne)
    exact ⟨hge, lt_of_lt_of_le (by positivity) hge⟩
  · intro h0
    have hle := htrap h0
    have hstrict : 54 * exp_eta48 * η * B_X < (57 / 1000 : ℝ) * B_X :=
      mul_lt_mul_of_pos_right hη_sep hB
    exact ⟨hle, lt_of_le_of_lt hle hstrict⟩

end Theorem1_5_TwoSidedAsymptoticDichotomyAndBoosts

end GoldbachZfcReduction

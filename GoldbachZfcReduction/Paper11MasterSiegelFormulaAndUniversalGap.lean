import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-
Paper 11 Module 1: Master Siegel Survival-Density Formula and Universal (0, 1/6) Gap
Formalizes Theorems 1.1 (8 declarations) and 1.2 (7 declarations) in pure ZFC
with autoImplicit = false.
-/

set_option autoImplicit false

namespace GoldbachZfcReduction

section Theorem1_1_MasterSiegelFormulaAndReflection

open scoped Classical

/-- Primitive even quadratic character modulo `8` (`χ_{8,+}`). -/
def paper11Chi8Even (x : ZMod 8) : ℤ :=
  if x = 1 ∨ x = 7 then 1 else if x = 3 ∨ x = 5 then -1 else 0

/-- Primitive odd quadratic character modulo `8` (`χ_{8,-}`). -/
def paper11Chi8Odd (x : ZMod 8) : ℤ :=
  if x = 1 ∨ x = 3 then 1 else if x = 5 ∨ x = 7 then -1 else 0

/-- Primitive quadratic character modulo `3` (`χ_{-3}`). -/
def paper11Chi3 (x : ZMod 3) : ℤ :=
  if x = 1 then 1 else if x = 2 then -1 else 0

/-- Primitive quadratic character modulo `4` (`χ_{-4}`). -/
def paper11Chi4 (x : ZMod 4) : ℤ :=
  if x = 1 then 1 else if x = 3 then -1 else 0

/-- Primitive quadratic character modulo `5` (`χ_5`). -/
def paper11Chi5 (x : ZMod 5) : ℤ :=
  if x = 1 ∨ x = 4 then 1 else if x = 2 ∨ x = 3 then -1 else 0

/-- Primitive quadratic character modulo `13` (`χ_{13}`). -/
def paper11Chi13 (x : ZMod 13) : ℤ :=
  if x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 9 ∨ x = 10 ∨ x = 12 then 1
  else if x = 2 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 11 then -1
  else 0

/-- Theorem 1.1(1): Exact algebraic indicator for `(-1, -1)` sign pairs when `u^2 = 1` and `v^2 = 1`. -/
theorem paper11_thm1_1_sign_pair_minus_minus_indicator
    {u v : ℚ} (hu : u * u = 1) (hv : v * v = 1) :
    (if (u = -1 ∧ v = -1) then (1 : ℚ) else 0) = (1 - u - v + u * v) / 4 := by
  have hu_cases : u = 1 ∨ u = -1 := by
    have h0 : (u - 1) * (u + 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.1 h0 with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hv_cases : v = 1 ∨ v = -1 := by
    have h0 : (v - 1) * (v + 1) = 0 := by linear_combination hv
    rcases mul_eq_zero.1 h0 with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hu_cases with rfl | rfl <;> rcases hv_cases with rfl | rfl <;> norm_num

/-- Theorem 1.1(2): Finite admissible residue-set `(-1, -1)` character-pair count identity
under any reflection involution `refl` preserving `A`. -/
theorem paper11_thm1_1_admissible_minus_minus_count_identity
    {α : Type*} (A : Finset α) (refl : α → α) (χ : α → ℚ)
    (hrefl_mem : ∀ a ∈ A, refl a ∈ A)
    (hrefl_inv : ∀ a ∈ A, refl (refl a) = a)
    (hχ_sq : ∀ a ∈ A, χ a * χ a = 1) :
    4 * ((A.filter (fun a => χ a = -1 ∧ χ (refl a) = -1)).card : ℚ) =
      (A.card : ℚ) - 2 * Finset.sum A (fun a => χ a) +
      Finset.sum A (fun a => χ a * χ (refl a)) := by
  have hcard :
      ((A.filter (fun a => χ a = -1 ∧ χ (refl a) = -1)).card : ℚ) =
      Finset.sum A (fun a => if (χ a = -1 ∧ χ (refl a) = -1) then (1 : ℚ) else 0) := by
    rw [← Finset.sum_filter]
    simp
  have hsum_ind :
      Finset.sum A (fun a => if (χ a = -1 ∧ χ (refl a) = -1) then (1 : ℚ) else 0) =
      Finset.sum A (fun a => (1 - χ a - χ (refl a) + χ a * χ (refl a)) / 4) := by
    refine Finset.sum_congr rfl (fun a ha => ?_)
    exact paper11_thm1_1_sign_pair_minus_minus_indicator
      (hχ_sq a ha) (hχ_sq (refl a) (hrefl_mem a ha))
  have hrefl_sum :
      Finset.sum A (fun a => χ (refl a)) = Finset.sum A (fun a => χ a) := by
    refine Finset.sum_bij (fun a _ => refl a) ?_ ?_ ?_ ?_
    · intro a ha
      exact hrefl_mem a ha
    · intro a1 ha1 a2 ha2 heq
      dsimp only at heq
      have h := congrArg refl heq
      rwa [hrefl_inv a1 ha1, hrefl_inv a2 ha2] at h
    · intro b hb
      refine ⟨refl b, hrefl_mem b hb, ?_⟩
      dsimp only
      exact hrefl_inv b hb
    · intro _ _
      rfl
  rw [hcard, hsum_ind]
  have hlin :
      4 * Finset.sum A (fun a => (1 - χ a - χ (refl a) + χ a * χ (refl a)) / 4) =
      Finset.sum A (fun _ => (1 : ℚ)) - Finset.sum A (fun a => χ a) -
      Finset.sum A (fun a => χ (refl a)) + Finset.sum A (fun a => χ a * χ (refl a)) := by
    rw [Finset.mul_sum]
    have hstep :
        Finset.sum A (fun a => 4 * ((1 - χ a - χ (refl a) + χ a * χ (refl a)) / 4)) =
        Finset.sum A (fun a => ((1 : ℚ) - χ a) - χ (refl a) + χ a * χ (refl a)) := by
      refine Finset.sum_congr rfl (fun a _ => by ring)
    rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [hlin, hrefl_sum]
  simp
  ring

/-- Theorem 1.1(3): Jacobsthal rational parametrization bijection `z = u⁻¹ - 1` on `F \ {0, 1}`
underlying the local unshared odd-prime correlation `c_ℓ(X) = -χ_ℓ(-1) / (ℓ - 2)`. -/
theorem paper11_thm1_1_jacobsthal_rational_bijection_on_punctured_field
    {F : Type*} [Field F] {u : F} (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
    let z : F := u⁻¹ - 1
    z ≠ 0 ∧ z ≠ -1 ∧ (z + 1)⁻¹ = u ∧ u * (1 - u) = z * ((z + 1)⁻¹) ^ 2 := by
  dsimp only
  have hinv_ne1 : u⁻¹ ≠ 1 := by
    intro h
    apply hu1
    have hmul := congrArg (fun x => u * x) h
    dsimp only at hmul
    rw [mul_inv_cancel₀ hu0, mul_one] at hmul
    exact hmul.symm
  have hz_ne0 : u⁻¹ - 1 ≠ 0 := sub_ne_zero.2 hinv_ne1
  have hz_nem1 : u⁻¹ - 1 ≠ -1 := by
    intro h
    have hinv0 : u⁻¹ = 0 := by
      have := congrArg (fun x => x + 1) h
      dsimp only at this
      simpa using this
    exact inv_ne_zero hu0 hinv0
  have hz_plus1 : (u⁻¹ - 1) + 1 = u⁻¹ := sub_add_cancel u⁻¹ 1
  have hrec : ((u⁻¹ - 1) + 1)⁻¹ = u := by
    rw [hz_plus1, inv_inv]
  refine ⟨hz_ne0, hz_nem1, hrec, ?_⟩
  rw [hrec]
  field_simp [hu0]
  ring

/-- Theorem 1.1(4): Case-free Master Siegel Survival-Density Formula
`δ_master = (K - 2 * μ_f * χ_X + sgn_D * μ_miss) / (4 * K)` unifying the coprime branch,
the non-coprime branch, the square-dividing `1/4` branch, and the `δ_{++} - δ_{--}` bias. -/
theorem paper11_thm1_1_master_siegel_formula_unifies_branches
    (K μ_f χ_X sgn_D μ_miss : ℚ) (hK : K ≠ 0) :
    (μ_miss = μ_f →
      (K - 2 * μ_f * χ_X + sgn_D * μ_miss) / (4 * K) =
      (K + (sgn_D * μ_f) - 2 * (μ_f * χ_X)) / (4 * K)) ∧
    (χ_X = 0 →
      (K - 2 * μ_f * χ_X + sgn_D * μ_miss) / (4 * K) =
      (K + sgn_D * μ_miss) / (4 * K)) ∧
    (χ_X = 0 → μ_miss = 0 →
      (K - 2 * μ_f * χ_X + sgn_D * μ_miss) / (4 * K) = (1 / 4 : ℚ)) ∧
    (((K + 2 * μ_f * χ_X + sgn_D * μ_miss) / (4 * K)) -
      ((K - 2 * μ_f * χ_X + sgn_D * μ_miss) / (4 * K)) = (μ_f * χ_X) / K) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [h]
    ring
  · intro h
    rw [h]
    ring
  · intro h1 h2
    rw [h1, h2]
    field_simp [hK]
    ring
  · field_simp [hK]
    ring

/-- Theorem 1.1(5): Deterministic pointwise real-character reflection on `ZMod 3` and `ZMod 4`. -/
theorem paper11_thm1_1_pointwise_character_reflection_mod3_and_mod4 :
    (∀ X n : ZMod 3, X ≠ 0 → n ≠ 0 → X - n ≠ 0 →
      X - n = n ∧ paper11Chi3 (X - n) = -paper11Chi3 (-1) * paper11Chi3 n) ∧
    (∀ n : ZMod 4, (n = 1 ∨ n = 3) →
      (2 : ZMod 4) - n = n ∧
      paper11Chi4 ((2 : ZMod 4) - n) = -paper11Chi4 (-1) * paper11Chi4 n ∧
      paper11Chi4 ((0 : ZMod 4) - n) = paper11Chi4 (-1) * paper11Chi4 n) := by
  decide

/-- Theorem 1.1(6): Deterministic pointwise reflection and correlation vanishing on `ZMod 8`
across all four even residue shifts `X ∈ {0, 2, 4, 6}` for both `χ_{8,+}` and `χ_{8,-}`. -/
theorem paper11_thm1_1_pointwise_character_reflection_mod8_all_even_shifts :
    (∀ n : ZMod 8, (n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7) →
      paper11Chi8Even ((4 : ZMod 8) - n) = -paper11Chi8Even (-1) * paper11Chi8Even n ∧
      paper11Chi8Odd ((4 : ZMod 8) - n) = -paper11Chi8Odd (-1) * paper11Chi8Odd n ∧
      paper11Chi8Even ((0 : ZMod 8) - n) = paper11Chi8Even (-1) * paper11Chi8Even n ∧
      paper11Chi8Odd ((0 : ZMod 8) - n) = paper11Chi8Odd (-1) * paper11Chi8Odd n) ∧
    (Finset.sum ({1, 3, 5, 7} : Finset (ZMod 8))
      (fun n => paper11Chi8Even n * paper11Chi8Even ((2 : ZMod 8) - n)) = 0 ∧
     Finset.sum ({1, 3, 5, 7} : Finset (ZMod 8))
      (fun n => paper11Chi8Odd n * paper11Chi8Odd ((2 : ZMod 8) - n)) = 0 ∧
     Finset.sum ({1, 3, 5, 7} : Finset (ZMod 8))
      (fun n => paper11Chi8Even n * paper11Chi8Even ((6 : ZMod 8) - n)) = 0 ∧
     Finset.sum ({1, 3, 5, 7} : Finset (ZMod 8))
      (fun n => paper11Chi8Odd n * paper11Chi8Odd ((6 : ZMod 8) - n)) = 0) := by
  decide

/-- Theorem 1.1(7): Global anti-parity trap lock when `χ(refl a) = -χ(a)` (`η = -1`, forcing
zero `(-1, -1)` survivors) versus constructive doubling when `χ(refl a) = χ(a)` (`η = +1`). -/
theorem paper11_thm1_1_global_antiparity_lock_at_eta_neg_one
    {α : Type*} (A : Finset α) (refl : α → α) (χ : α → ℚ)
    (hrefl_mem : ∀ a ∈ A, refl a ∈ A)
    (hrefl_inv : ∀ a ∈ A, refl (refl a) = a)
    (hχ_sq : ∀ a ∈ A, χ a * χ a = 1) :
    ((∀ a ∈ A, χ (refl a) = -χ a) →
      (A.filter (fun a => χ a = -1 ∧ χ (refl a) = -1)).card = 0) ∧
    ((∀ a ∈ A, χ (refl a) = χ a) →
      2 * ((A.filter (fun a => χ a = -1 ∧ χ (refl a) = -1)).card : ℚ) =
        (A.card : ℚ) - Finset.sum A (fun a => χ a)) := by
  have hid := paper11_thm1_1_admissible_minus_minus_count_identity
    A refl χ hrefl_mem hrefl_inv hχ_sq
  constructor
  · intro hanti
    have hcorr : Finset.sum A (fun a => χ a * χ (refl a)) = -(A.card : ℚ) := by
      have hcongr :
          Finset.sum A (fun a => χ a * χ (refl a)) =
          Finset.sum A (fun _ => (-1 : ℚ)) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [hanti a ha]
        have hsq := hχ_sq a ha
        linear_combination -hsq
      rw [hcongr]
      simp
    -- Also every element in A has χ a = -1 ∧ -χ a = -1 impossible
    by_contra hne0
    obtain ⟨a, ha_fil⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne0)
    obtain ⟨haA, h1, h2⟩ := Finset.mem_filter.1 ha_fil
    rw [hanti a haA, h1] at h2
    norm_num at h2
  · intro hsym
    have hcorr : Finset.sum A (fun a => χ a * χ (refl a)) = (A.card : ℚ) := by
      have hcongr :
          Finset.sum A (fun a => χ a * χ (refl a)) =
          Finset.sum A (fun _ => (1 : ℚ)) := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [hsym a ha]
        exact hχ_sq a ha
      rw [hcongr]
      simp
    rw [hcorr] at hid
    linarith

/-- Theorem 1.1(8): Exact four-quadrant `(++, +-, -+, --)` partition of unity for sign pairs. -/
theorem paper11_thm1_1_four_sign_quadrant_partition_of_unity
    {u v : ℚ} (hu : u * u = 1) (hv : v * v = 1) :
    let q_pp : ℚ := (1 + u + v + u * v) / 4
    let q_pm : ℚ := (1 + u - v - u * v) / 4
    let q_mp : ℚ := (1 - u + v - u * v) / 4
    let q_mm : ℚ := (1 - u - v + u * v) / 4
    0 ≤ q_pp ∧ 0 ≤ q_pm ∧ 0 ≤ q_mp ∧ 0 ≤ q_mm ∧
    q_pp + q_pm + q_mp + q_mm = 1 ∧
    q_pp - q_mm = (u + v) / 2 := by
  dsimp only
  have hu_cases : u = 1 ∨ u = -1 := by
    have h0 : (u - 1) * (u + 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.1 h0 with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hv_cases : v = 1 ∨ v = -1 := by
    have h0 : (v - 1) * (v + 1) = 0 := by linear_combination hv
    rcases mul_eq_zero.1 h0 with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hu_cases with rfl | rfl <;> rcases hv_cases with rfl | rfl <;> norm_num

end Theorem1_1_MasterSiegelFormulaAndReflection

section Theorem1_2_UniversalOneSixthSurvivalGap

open scoped Classical

/-- Theorem 1.2(1): No finite set `S` of odd primes satisfies `∏_{ℓ ∈ S} (ℓ - 2) = 7`,
because `7` is prime while `7 + 2 = 9 = 3 * 3` is composite. -/
theorem paper11_thm1_2_odd_prime_sub_two_prod_ne_seven
    (S : Finset ℕ)
    (hodd_primes : ∀ ℓ ∈ S, Nat.Prime ℓ ∧ 3 ≤ ℓ) :
    Finset.prod S (fun ℓ => ℓ - 2) ≠ 7 := by
  intro hprod7
  have hex : ∃ ℓ ∈ S, ℓ - 2 ≠ 1 := by
    by_contra hall
    push_neg at hall
    have h1 : Finset.prod S (fun ℓ => ℓ - 2) = 1 := by
      calc
        Finset.prod S (fun ℓ => ℓ - 2) = Finset.prod S (fun _ => 1) :=
          Finset.prod_congr rfl hall
        _ = 1 := by simp
    omega
  rcases hex with ⟨ℓ, hℓS, hℓ_ne1⟩
  have hdiv7 : ℓ - 2 ∣ 7 := by
    rw [← hprod7]
    exact Finset.dvd_prod_of_mem (fun x => x - 2) hℓS
  have hp7 : Nat.Prime 7 := by decide
  have hℓ7 : ℓ - 2 = 7 := ((Nat.dvd_prime hp7).1 hdiv7).resolve_left hℓ_ne1
  obtain ⟨hℓ_prime, _⟩ := hodd_primes ℓ hℓS
  have hℓ9 : ℓ = 9 := by omega
  subst hℓ9
  have hnot9 : ¬ Nat.Prime 9 := by decide
  exact hnot9 hℓ_prime

/-- Theorem 1.2(2): For any finite set `S` of odd integers `ℓ ≥ 3`, `K = ∏_{ℓ ∈ S} (ℓ - 2)`
is an odd positive integer congruent modulo `4` to `∏_{ℓ ∈ S} (-χ_{-4}(ℓ))`. -/
theorem paper11_thm1_2_odd_prime_sub_two_prod_mod_four
    (S : Finset ℕ) :
    (∀ ℓ ∈ S, 3 ≤ ℓ ∧ ℓ % 2 = 1) →
    1 ≤ Finset.prod S (fun ℓ => ℓ - 2) ∧
    (Finset.prod S (fun ℓ => ℓ - 2)) % 2 = 1 ∧
    ((Finset.prod S (fun ℓ => ℓ - 2) : ℕ) : ℤ) ≡
      Finset.prod S (fun ℓ => if ℓ % 4 = 1 then (-1 : ℤ) else (1 : ℤ)) [ZMOD 4] := by
  induction S using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨by simp, by simp, ?_⟩
      rfl
  | @insert q T hq_not_mem ih =>
      intro hST
      obtain ⟨hq3, hq_odd⟩ := hST q (Finset.mem_insert_self q T)
      obtain ⟨hT_pos, hT_odd, hT_mod4⟩ :=
        ih (fun ℓ hℓ => hST ℓ (Finset.mem_insert_of_mem hℓ))
      rw [Finset.prod_insert hq_not_mem, Finset.prod_insert hq_not_mem]
      have hq_sub_pos : 1 ≤ q - 2 := by omega
      refine ⟨Nat.mul_le_mul hq_sub_pos hT_pos, ?_, ?_⟩
      · have hq2_nat : (q - 2) % 2 = 1 := by omega
        rw [Nat.mul_mod, hq2_nat, hT_odd]
      · rw [Nat.cast_mul]
        have hq_mod4 : (((q - 2 : ℕ) : ℤ)) ≡
            (if q % 4 = 1 then (-1 : ℤ) else (1 : ℤ)) [ZMOD 4] := by
          have hq_subZ : (((q - 2 : ℕ) : ℤ)) = (q : ℤ) - 2 := Nat.cast_sub (by omega)
          have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
          rcases hq4 with h1 | h3
          · rw [if_pos h1, Int.modEq_iff_dvd, hq_subZ]
            refine ⟨-((q / 4 : ℕ) : ℤ), ?_⟩
            omega
          · rw [if_neg (by omega), Int.modEq_iff_dvd, hq_subZ]
            refine ⟨-((q / 4 : ℕ) : ℤ), ?_⟩
            omega
        exact Int.ModEq.mul hq_mod4 hT_mod4

/-- Theorem 1.2(3): Universal non-coprime `(0, 1/6)` survival-density gap and exact
characterization of both `δ = 0` (`K = 1 ∧ m = -1`) and `δ = 1/6` (`K = 3 ∧ m = -1`). -/
theorem paper11_thm1_2_noncoprime_universal_one_sixth_gap
    {K : ℕ} (hK_pos : 1 ≤ K) (hK_odd : K % 2 = 1)
    {m : ℤ} (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    let δ : ℚ := ((K : ℚ) + (m : ℚ)) / (4 * (K : ℚ))
    (δ = 0 ↔ (K = 1 ∧ m = -1)) ∧
    (δ = (1 / 6 : ℚ) ↔ (K = 3 ∧ m = -1)) ∧
    (δ = 0 ∨ (1 / 6 : ℚ) ≤ δ) := by
  dsimp only
  have h4K_pos : (0 : ℚ) < 4 * (K : ℚ) := by positivity
  have h4K_ne : 4 * (K : ℚ) ≠ 0 := ne_of_gt h4K_pos
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h0
      have hnum : (K : ℚ) + (m : ℚ) = 0 := (div_eq_zero_iff.1 h0).resolve_right h4K_ne
      have hnumZ : (K : ℤ) + m = 0 := by exact_mod_cast hnum
      rcases hm with rfl | rfl | rfl <;> omega
    · rintro ⟨rfl, rfl⟩
      norm_num
  · constructor
    · intro h16
      have hmul : 6 * ((K : ℚ) + (m : ℚ)) = 4 * (K : ℚ) := by
        rw [div_eq_iff h4K_ne] at h16
        linarith
      have hmulZ : 6 * ((K : ℤ) + m) = 4 * (K : ℤ) := by exact_mod_cast hmul
      rcases hm with rfl | rfl | rfl <;> omega
    · rintro ⟨rfl, rfl⟩
      norm_num
  · have hK_cases : K = 1 ∨ 3 ≤ K := by omega
    rcases hK_cases with rfl | hK3
    · rcases hm with rfl | rfl | rfl
      · left; norm_num
      · right; norm_num
      · right; norm_num
    · right
      rw [le_div_iff₀ h4K_pos]
      have hKQ : (3 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK3
      have hmQ : (-1 : ℚ) ≤ (m : ℚ) := by
        rcases hm with rfl | rfl | rfl <;> norm_num
      linarith

/-- Theorem 1.2(4): Sharp coprime `2 / 11 > 1 / 6` lower bound across all odd squarefree
conductors with `K = ∏_{ℓ ∈ S} (ℓ - 2) > 3` (`f_* ∉ {1, 3, 5, 15}`). -/
theorem paper11_thm1_2_coprime_sharp_two_elevenths_floor_gt_three
    (S : Finset ℕ)
    (hprimes : ∀ ℓ ∈ S, Nat.Prime ℓ ∧ 3 ≤ ℓ)
    (hK_gt3 : 3 < Finset.prod S (fun ℓ => ℓ - 2))
    {ε1 : ℤ} (hε1 : ε1 = 1 ∨ ε1 = -1) :
    let K : ℕ := Finset.prod S (fun ℓ => ℓ - 2)
    let ε2 : ℤ := Finset.prod S (fun ℓ => if ℓ % 4 = 1 then (-1 : ℤ) else (1 : ℤ))
    (2 / 11 : ℚ) ≤ ((K : ℚ) + (ε2 : ℚ) - 2 * (ε1 : ℚ)) / (4 * (K : ℚ)) ∧
    (1 / 6 : ℚ) < (2 / 11 : ℚ) := by
  dsimp only
  refine ⟨?_, by norm_num⟩
  set K : ℕ := Finset.prod S (fun ℓ => ℓ - 2)
  set ε2 : ℤ := Finset.prod S (fun ℓ => if ℓ % 4 = 1 then (-1 : ℤ) else (1 : ℤ))
  have hodd_all : ∀ ℓ ∈ S, 3 ≤ ℓ ∧ ℓ % 2 = 1 := by
    intro ℓ hℓ
    obtain ⟨hp, h3⟩ := hprimes ℓ hℓ
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact ⟨h3, hodd⟩
  obtain ⟨_, hK_odd, hK_mod4⟩ := paper11_thm1_2_odd_prime_sub_two_prod_mod_four S hodd_all
  have hK_ne7 : K ≠ 7 := paper11_thm1_2_odd_prime_sub_two_prod_ne_seven S hprimes
  have hK_mod4' : (K : ℤ) ≡ ε2 [ZMOD 4] := hK_mod4
  have hε2_cases : ε2 = 1 ∨ ε2 = -1 := by
    have hsq : ε2 * ε2 = 1 := by
      dsimp only [ε2]
      rw [← Finset.prod_mul_distrib]
      calc
        Finset.prod S (fun ℓ => (if ℓ % 4 = 1 then (-1 : ℤ) else 1) *
          (if ℓ % 4 = 1 then (-1 : ℤ) else 1)) =
        Finset.prod S (fun _ => (1 : ℤ)) := by
          refine Finset.prod_congr rfl (fun ℓ _ => ?_)
          by_cases h : ℓ % 4 = 1 <;> simp [h]
        _ = 1 := by simp
    have h0 : (ε2 - 1) * (ε2 + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 h0 with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hε1_le1 : (ε1 : ℚ) ≤ 1 := by
    rcases hε1 with rfl | rfl <;> norm_num
  have hK_posQ : (0 : ℚ) < 4 * (K : ℚ) := by
    have : 0 < K := by omega
    positivity
  rw [le_div_iff₀ hK_posQ]
  have hK_cases : K = 5 ∨ K = 9 ∨ 11 ≤ K := by omega
  rcases hK_cases with h5 | h9 | h11
  · have hmod : (5 : ℤ) ≡ ε2 [ZMOD 4] := by
      have hk5 : (K : ℤ) = 5 := by exact_mod_cast h5
      rwa [hk5] at hK_mod4'
    have hε2_eq1 : ε2 = 1 := by
      rcases hε2_cases with h1 | hm1
      · exact h1
      · rw [hm1, Int.modEq_iff_dvd] at hmod
        rcases hmod with ⟨t, ht⟩
        omega
    have hKQ : (K : ℚ) = 5 := by exact_mod_cast h5
    have hε2Q : (ε2 : ℚ) = 1 := by exact_mod_cast hε2_eq1
    linarith
  · have hmod : (9 : ℤ) ≡ ε2 [ZMOD 4] := by
      have hk9 : (K : ℤ) = 9 := by exact_mod_cast h9
      rwa [hk9] at hK_mod4'
    have hε2_eq1 : ε2 = 1 := by
      rcases hε2_cases with h1 | hm1
      · exact h1
      · rw [hm1, Int.modEq_iff_dvd] at hmod
        rcases hmod with ⟨t, ht⟩
        omega
    have hKQ : (K : ℚ) = 9 := by exact_mod_cast h9
    have hε2Q : (ε2 : ℚ) = 1 := by exact_mod_cast hε2_eq1
    linarith
  · have hKQ : (11 : ℚ) ≤ (K : ℚ) := by exact_mod_cast h11
    have hε2_ge : (-1 : ℚ) ≤ (ε2 : ℚ) := by
      rcases hε2_cases with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    linarith

/-- Theorem 1.2(5): Universal coprime `(0, 2/11)` survival-density gap across ALL odd squarefree
conductors `f_* ≥ 3` (including `f_* ∈ {3, 5, 15}` where `δ ∈ {0, 1}` or `{0, 1/3}`). -/
theorem paper11_thm1_2_coprime_universal_two_elevenths_gap
    (S : Finset ℕ)
    (hprimes : ∀ ℓ ∈ S, Nat.Prime ℓ ∧ 3 ≤ ℓ)
    {ε1 : ℤ} (hε1 : ε1 = 1 ∨ ε1 = -1) :
    let K : ℕ := Finset.prod S (fun ℓ => ℓ - 2)
    let ε2 : ℤ := Finset.prod S (fun ℓ => if ℓ % 4 = 1 then (-1 : ℤ) else (1 : ℤ))
    let δ : ℚ := ((K : ℚ) + (ε2 : ℚ) - 2 * (ε1 : ℚ)) / (4 * (K : ℚ))
    (δ = 0 ∨ (2 / 11 : ℚ) ≤ δ) ∧ (δ = 0 ∨ (1 / 6 : ℚ) ≤ δ) := by
  dsimp only
  set K : ℕ := Finset.prod S (fun ℓ => ℓ - 2)
  set ε2 : ℤ := Finset.prod S (fun ℓ => if ℓ % 4 = 1 then (-1 : ℤ) else (1 : ℤ))
  have hmain :
      ((K : ℚ) + (ε2 : ℚ) - 2 * (ε1 : ℚ)) / (4 * (K : ℚ)) = 0 ∨
      (2 / 11 : ℚ) ≤ ((K : ℚ) + (ε2 : ℚ) - 2 * (ε1 : ℚ)) / (4 * (K : ℚ)) := by
    have hodd_all : ∀ ℓ ∈ S, 3 ≤ ℓ ∧ ℓ % 2 = 1 := by
      intro ℓ hℓ
      obtain ⟨hp, h3⟩ := hprimes ℓ hℓ
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact ⟨h3, hodd⟩
    obtain ⟨_, _, hK_mod4⟩ := paper11_thm1_2_odd_prime_sub_two_prod_mod_four S hodd_all
    have hε2_cases : ε2 = 1 ∨ ε2 = -1 := by
      have hsq : ε2 * ε2 = 1 := by
        dsimp only [ε2]
        rw [← Finset.prod_mul_distrib]
        calc
          Finset.prod S (fun ℓ => (if ℓ % 4 = 1 then (-1 : ℤ) else 1) *
            (if ℓ % 4 = 1 then (-1 : ℤ) else 1)) =
          Finset.prod S (fun _ => (1 : ℤ)) := by
            refine Finset.prod_congr rfl (fun ℓ _ => ?_)
            by_cases h : ℓ % 4 = 1 <;> simp [h]
          _ = 1 := by simp
      have h0 : (ε2 - 1) * (ε2 + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 h0 with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hK_split : K = 1 ∨ K = 3 ∨ 3 < K := by
      obtain ⟨hpos, hodd, _⟩ := paper11_thm1_2_odd_prime_sub_two_prod_mod_four S hodd_all
      omega
    rcases hK_split with h1 | h3 | hgt3
    · have hmod : (1 : ℤ) ≡ ε2 [ZMOD 4] := by
        have hk1 : (K : ℤ) = 1 := by exact_mod_cast h1
        have hm : (K : ℤ) ≡ ε2 [ZMOD 4] := hK_mod4
        rwa [hk1] at hm
      have hε2_1 : ε2 = 1 := by
        rcases hε2_cases with he1 | hem1
        · exact he1
        · rw [hem1, Int.modEq_iff_dvd] at hmod
          rcases hmod with ⟨t, ht⟩
          omega
      have hKQ : (K : ℚ) = 1 := by exact_mod_cast h1
      rw [hKQ, hε2_1]
      rcases hε1 with rfl | rfl
      · left; norm_num
      · right; norm_num
    · have hmod : (3 : ℤ) ≡ ε2 [ZMOD 4] := by
        have hk3 : (K : ℤ) = 3 := by exact_mod_cast h3
        have hm : (K : ℤ) ≡ ε2 [ZMOD 4] := hK_mod4
        rwa [hk3] at hm
      have hε2_m1 : ε2 = -1 := by
        rcases hε2_cases with he1 | hem1
        · rw [he1, Int.modEq_iff_dvd] at hmod
          rcases hmod with ⟨t, ht⟩
          omega
        · exact hem1
      have hKQ : (K : ℚ) = 3 := by exact_mod_cast h3
      rw [hKQ, hε2_m1]
      rcases hε1 with rfl | rfl
      · left; norm_num
      · right; norm_num
    · right
      exact (paper11_thm1_2_coprime_sharp_two_elevenths_floor_gt_three S hprimes hgt3 hε1).1
  refine ⟨hmain, ?_⟩
  rcases hmain with h0 | hge
  · exact Or.inl h0
  · exact Or.inr (le_trans (by norm_num : (1 / 6 : ℚ) ≤ 2 / 11) hge)

/-- Theorem 1.2(6): Master Universal `(0, 1/6)` Survival-Density Gap combining both the
coprime branch (`gcd(f_*, X) = 1`) and the non-coprime branch (`gcd(f_*, X) > 1`). -/
theorem paper11_thm1_2_master_universal_one_sixth_survival_gap
    (S_miss : Finset ℕ)
    (hprimes : ∀ ℓ ∈ S_miss, Nat.Prime ℓ ∧ 3 ≤ ℓ)
    (is_coprime : Bool)
    {ε1 m : ℤ}
    (hε1 : ε1 = 1 ∨ ε1 = -1)
    (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    let K : ℕ := Finset.prod S_miss (fun ℓ => ℓ - 2)
    let ε2 : ℤ := Finset.prod S_miss (fun ℓ => if ℓ % 4 = 1 then (-1 : ℤ) else (1 : ℤ))
    let δ : ℚ := if is_coprime
      then ((K : ℚ) + (ε2 : ℚ) - 2 * (ε1 : ℚ)) / (4 * (K : ℚ))
      else ((K : ℚ) + (m : ℚ)) / (4 * (K : ℚ))
    δ = 0 ∨ (1 / 6 : ℚ) ≤ δ := by
  dsimp only
  cases is_coprime with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hodd_all : ∀ ℓ ∈ S_miss, 3 ≤ ℓ ∧ ℓ % 2 = 1 := by
        intro ℓ hℓ
        obtain ⟨hp, h3⟩ := hprimes ℓ hℓ
        rcases hp.eq_two_or_odd with rfl | hodd
        · omega
        · exact ⟨h3, hodd⟩
      obtain ⟨hK_pos, hK_odd, _⟩ :=
        paper11_thm1_2_odd_prime_sub_two_prod_mod_four S_miss hodd_all
      exact (paper11_thm1_2_noncoprime_universal_one_sixth_gap hK_pos hK_odd hm).2.2
  | true =>
      simp only [↓reduceIte]
      exact (paper11_thm1_2_coprime_universal_two_elevenths_gap S_miss hprimes hε1).2

/-- Theorem 1.2(7): Direct residue-by-residue verification of the sharp coprime `2 / 11`
witness (`D = -39, X = 2`), the sharp non-coprime `1 / 6` witnesses (`D = -20, X = 2` and `X = 6`),
and the `D = -15, X = 6` sign-reflection evaluation (`1 / 3 > 1 / 6`). -/
theorem paper11_thm1_2_sharp_boundary_witnesses_verified :
    (let A39 := (Finset.univ : Finset (ZMod 39)).filter (fun n =>
        paper11Chi3 (ZMod.castHom (by decide : 3 ∣ 39) (ZMod 3) n) ≠ 0 ∧
        paper11Chi13 (ZMod.castHom (by decide : 13 ∣ 39) (ZMod 13) n) ≠ 0 ∧
        paper11Chi3 (ZMod.castHom (by decide : 3 ∣ 39) (ZMod 3) ((2 : ZMod 39) - n)) ≠ 0 ∧
        paper11Chi13 (ZMod.castHom (by decide : 13 ∣ 39) (ZMod 13) ((2 : ZMod 39) - n)) ≠ 0)
     let A39_mm := A39.filter (fun n =>
        paper11Chi3 (ZMod.castHom (by decide : 3 ∣ 39) (ZMod 3) n) *
          paper11Chi13 (ZMod.castHom (by decide : 13 ∣ 39) (ZMod 13) n) = -1 ∧
        paper11Chi3 (ZMod.castHom (by decide : 3 ∣ 39) (ZMod 3) ((2 : ZMod 39) - n)) *
          paper11Chi13 (ZMod.castHom (by decide : 13 ∣ 39) (ZMod 13) ((2 : ZMod 39) - n)) = -1)
     A39.card = 11 ∧ A39_mm.card = 2) ∧
    (let A20_2 := (Finset.univ : Finset (ZMod 20)).filter (fun n =>
        paper11Chi4 (ZMod.castHom (by decide : 4 ∣ 20) (ZMod 4) n) ≠ 0 ∧
        paper11Chi5 (ZMod.castHom (by decide : 5 ∣ 20) (ZMod 5) n) ≠ 0 ∧
        paper11Chi4 (ZMod.castHom (by decide : 4 ∣ 20) (ZMod 4) ((2 : ZMod 20) - n)) ≠ 0 ∧
        paper11Chi5 (ZMod.castHom (by decide : 5 ∣ 20) (ZMod 5) ((2 : ZMod 20) - n)) ≠ 0)
     let A20_2_mm := A20_2.filter (fun n =>
        paper11Chi4 (ZMod.castHom (by decide : 4 ∣ 20) (ZMod 4) n) *
          paper11Chi5 (ZMod.castHom (by decide : 5 ∣ 20) (ZMod 5) n) = -1 ∧
        paper11Chi4 (ZMod.castHom (by decide : 4 ∣ 20) (ZMod 4) ((2 : ZMod 20) - n)) *
          paper11Chi5 (ZMod.castHom (by decide : 5 ∣ 20) (ZMod 5) ((2 : ZMod 20) - n)) = -1)
     A20_2.card = 6 ∧ A20_2_mm.card = 1) ∧
    (let A15_6 := (Finset.univ : Finset (ZMod 15)).filter (fun n =>
        paper11Chi3 (ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) n) ≠ 0 ∧
        paper11Chi5 (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) n) ≠ 0 ∧
        paper11Chi3 (ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) ((6 : ZMod 15) - n)) ≠ 0 ∧
        paper11Chi5 (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) ((6 : ZMod 15) - n)) ≠ 0)
     let A15_6_mm := A15_6.filter (fun n =>
        paper11Chi3 (ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) n) *
          paper11Chi5 (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) n) = -1 ∧
        paper11Chi3 (ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) ((6 : ZMod 15) - n)) *
          paper11Chi5 (ZMod.castHom (by decide : 5 ∣ 15) (ZMod 5) ((6 : ZMod 15) - n)) = -1)
     A15_6.card = 6 ∧ A15_6_mm.card = 2) := by
  decide

end Theorem1_2_UniversalOneSixthSurvivalGap

end GoldbachZfcReduction

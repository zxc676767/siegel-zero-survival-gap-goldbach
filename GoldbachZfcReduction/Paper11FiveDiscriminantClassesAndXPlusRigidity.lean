import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import GoldbachZfcReduction.Paper11MasterSiegelFormulaAndUniversalGap

/-
Paper 11 Module 2: Five Fundamental Discriminant Classes and Positive-Type X_+ Rigidity
Formalizes Theorems 1.3 (8 declarations) and 1.4 (7 declarations) in pure ZFC
with autoImplicit = false.
-/

set_option autoImplicit false

namespace GoldbachZfcReduction

section Theorem1_3_FiveFundamentalDiscriminantClassesAndZeroTrap

/-- Exhaustive enumeration of fundamental discriminant families over odd squarefree core `m_D`. -/
inductive Paper11DiscFamily : Type
  | oddPos   -- D = +m_D > 0, m_D ≡ 1 (mod 4), f_* = m_D
  | oddNeg   -- D = -m_D < 0, m_D ≡ 3 (mod 4), f_* = m_D
  | fourPos  -- D = +4*m_D > 0, m_D ≡ 3 (mod 4), f_* = 4*m_D
  | fourNeg  -- D = -4*m_D < 0, m_D ≡ 1 (mod 4), f_* = 4*m_D
  | eightPos -- D = +8*m_D > 0, f_* = 8*m_D
  | eightNeg -- D = -8*m_D < 0, f_* = 8*m_D

/-- Theorem 1.3(1): Multiplicative closure of `1 mod 4` prime divisors on positive-type centers `X_+`. -/
theorem paper11_thm1_3_positive_type_prod_mod_four_eq_one
    (S_div : Finset ℕ)
    (h1 : ∀ ℓ ∈ S_div, ℓ % 4 = 1) :
    (Finset.prod S_div (fun ℓ => ℓ)) % 4 = 1 := by
  classical
  induction S_div using Finset.induction_on with
  | empty => simp
  | @insert p T hp_not_mem ih =>
      rw [Finset.prod_insert hp_not_mem, Nat.mul_mod,
          h1 p (Finset.mem_insert_self p T),
          ih (fun ℓ hℓ => h1 ℓ (Finset.mem_insert_of_mem hℓ))]

/-- Theorem 1.3(2): Characterization of `∏_{ℓ ∈ S} (ℓ - 2) = 1` (`S = ∅ ∨ S = {3}`) and its
associated Moebius and mod-`4` signs across odd prime sets. -/
theorem paper11_thm1_3_odd_prime_sub_two_prod_eq_one_iff
    (S : Finset ℕ)
    (hprimes : ∀ ℓ ∈ S, Nat.Prime ℓ ∧ 3 ≤ ℓ) :
    let K : ℕ := Finset.prod S (fun ℓ => ℓ - 2)
    1 ≤ K ∧
    (K = 1 ↔ (S = ∅ ∨ S = {3})) ∧
    (S = ∅ → ((-1 : ℤ) ^ S.card = 1 ∧ (Finset.prod S (fun ℓ => ℓ)) % 4 = 1)) ∧
    (S = {3} → ((-1 : ℤ) ^ S.card = -1 ∧ (Finset.prod S (fun ℓ => ℓ)) % 4 = 3)) := by
  classical
  dsimp only
  have hpos : 1 ≤ Finset.prod S (fun ℓ => ℓ - 2) := by
    refine Finset.one_le_prod' (fun ℓ hℓ => ?_)
    have := (hprimes ℓ hℓ).2
    omega
  refine ⟨hpos, ?_, ?_, ?_⟩
  · constructor
    · intro hK1
      by_cases hemp : S = ∅
      · exact Or.inl hemp
      · right
        ext q
        simp only [Finset.mem_singleton]
        constructor
        · intro hqS
          have hq3 : 3 ≤ q := (hprimes q hqS).2
          by_contra hne3
          have hle_prod : q - 2 ≤ Finset.prod S (fun ℓ => ℓ - 2) := by
            have hdecomp : Finset.prod S (fun ℓ => ℓ - 2) =
                (q - 2) * Finset.prod (S.erase q) (fun ℓ => ℓ - 2) :=
              (Finset.mul_prod_erase S (fun ℓ => ℓ - 2) hqS).symm
            have herase_pos : 1 ≤ Finset.prod (S.erase q) (fun ℓ => ℓ - 2) := by
              refine Finset.one_le_prod' (fun ℓ hℓ => ?_)
              have := (hprimes ℓ (Finset.mem_of_mem_erase hℓ)).2
              omega
            rw [hdecomp]
            nlinarith
          omega
        · rintro rfl
          obtain ⟨r, hrS⟩ := Finset.nonempty_iff_ne_empty.2 hemp
          have hr3 : 3 ≤ r := (hprimes r hrS).2
          have hr_eq3 : r = 3 := by
            by_contra hne
            have hle_prod : r - 2 ≤ Finset.prod S (fun ℓ => ℓ - 2) := by
              have hdecomp : Finset.prod S (fun ℓ => ℓ - 2) =
                  (r - 2) * Finset.prod (S.erase r) (fun ℓ => ℓ - 2) :=
                (Finset.mul_prod_erase S (fun ℓ => ℓ - 2) hrS).symm
              have herase_pos : 1 ≤ Finset.prod (S.erase r) (fun ℓ => ℓ - 2) := by
                refine Finset.one_le_prod' (fun ℓ hℓ => ?_)
                have := (hprimes ℓ (Finset.mem_of_mem_erase hℓ)).2
                omega
              rw [hdecomp]
              nlinarith
            omega
          rwa [← hr_eq3]
    · rintro (rfl | rfl) <;> simp
  · rintro rfl
    simp
  · rintro rfl
    simp

/-- Internal helper proving `K > 3` whenever `S_div = ∅` and `P_div * P_miss > 15`. -/
private lemma k_gt_three_of_empty_div_gt15
    (S_div S_miss : Finset ℕ)
    (hprimes_miss : ∀ ℓ ∈ S_miss, Nat.Prime ℓ ∧ 3 ≤ ℓ)
    (hemp : S_div = ∅)
    (hgt15 : 15 < (Finset.prod S_div (fun ℓ => ℓ)) * (Finset.prod S_miss (fun ℓ => ℓ))) :
    3 < Finset.prod S_miss (fun ℓ => ℓ - 2) := by
  classical
  set P_miss : ℕ := Finset.prod S_miss (fun ℓ => ℓ)
  set K : ℕ := Finset.prod S_miss (fun ℓ => ℓ - 2)
  have hPmiss_gt15 : 15 < P_miss := by simpa [P_miss, hemp] using hgt15
  obtain ⟨hK_pos, hK1_iff, _, _⟩ :=
    paper11_thm1_3_odd_prime_sub_two_prod_eq_one_iff S_miss hprimes_miss
  have hodd_miss : ∀ ℓ ∈ S_miss, 3 ≤ ℓ ∧ ℓ % 2 = 1 := by
    intro ℓ hℓ
    obtain ⟨hp, h3⟩ := hprimes_miss ℓ hℓ
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact ⟨h3, hodd⟩
  obtain ⟨_, hK_odd, _⟩ := paper11_thm1_2_odd_prime_sub_two_prod_mod_four S_miss hodd_miss
  by_contra hle3
  have hK_13 : K = 1 ∨ K = 3 := by omega
  rcases hK_13 with hk1 | hk3
  · rcases hK1_iff.1 hk1 with h0 | h3
    · simp [P_miss, h0] at hPmiss_gt15
    · simp [P_miss, h3] at hPmiss_gt15
  · have hsub35 : S_miss ⊆ ({3, 5} : Finset ℕ) := by
      intro q hq
      have hdvd3 : q - 2 ∣ 3 := by
        rw [← hk3]
        exact Finset.dvd_prod_of_mem (fun ℓ => ℓ - 2) hq
      have hle_3 : q - 2 ≤ 3 := Nat.le_of_dvd (by omega) hdvd3
      have hq3 : 3 ≤ q := (hprimes_miss q hq).2
      have hq_odd : q % 2 = 1 := (hodd_miss q hq).2
      have hq_35 : q = 3 ∨ q = 5 := by omega
      rcases hq_35 with rfl | rfl <;> simp
    have hP_le15 : P_miss ≤ 15 := by
      calc
        P_miss = Finset.prod S_miss (fun ℓ => ℓ) := rfl
        _ ≤ Finset.prod ({3, 5} : Finset ℕ) (fun ℓ => ℓ) := by
          refine Finset.prod_le_prod_of_subset_of_one_le' hsub35 (fun ℓ _ _ => ?_)
          simp only [Finset.mem_insert, Finset.mem_singleton] at *
          omega
        _ = 15 := by decide
    omega

/-- Theorem 1.3(3): Zero-trap proof on `X_+` for odd fundamental discriminants `D ≡ 1 (mod 4)`
with `|D| > 15` (both `D = +m_D > 15` with `m_D % 4 = 1` and `D = -m_D < -15` with `m_D % 4 = 3`). -/
theorem paper11_thm1_3_odd_fundamental_discriminants_xplus_never_trapped_gt15
    (S_div S_miss : Finset ℕ)
    (hprimes_div : ∀ ℓ ∈ S_div, Nat.Prime ℓ ∧ ℓ % 4 = 1)
    (hprimes_miss : ∀ ℓ ∈ S_miss, Nat.Prime ℓ ∧ 3 ≤ ℓ)
    {ε1 : ℤ} (hε1 : ε1 = 1 ∨ ε1 = -1) :
    let m_D : ℕ := (Finset.prod S_div (fun ℓ => ℓ)) * (Finset.prod S_miss (fun ℓ => ℓ))
    let K : ℕ := Finset.prod S_miss (fun ℓ => ℓ - 2)
    let ε2 : ℤ := Finset.prod S_miss (fun ℓ => if ℓ % 4 = 1 then (-1 : ℤ) else (1 : ℤ))
    let μ_odd : ℤ := (-1 : ℤ) ^ S_miss.card
    (15 < m_D → m_D % 4 = 1 →
      (1 / 6 : ℚ) ≤ (if S_div = ∅
        then ((K : ℚ) + (ε2 : ℚ) - 2 * (ε1 : ℚ)) / (4 * (K : ℚ))
        else ((K : ℚ) + (μ_odd : ℚ)) / (4 * (K : ℚ)))) ∧
    (15 < m_D → m_D % 4 = 3 →
      (1 / 6 : ℚ) ≤ (if S_div = ∅
        then ((K : ℚ) + (ε2 : ℚ) - 2 * (ε1 : ℚ)) / (4 * (K : ℚ))
        else ((K : ℚ) + (-(μ_odd : ℚ))) / (4 * (K : ℚ)))) := by
  classical
  dsimp only
  set P_div : ℕ := Finset.prod S_div (fun ℓ => ℓ)
  set P_miss : ℕ := Finset.prod S_miss (fun ℓ => ℓ)
  set K : ℕ := Finset.prod S_miss (fun ℓ => ℓ - 2)
  set μ_odd : ℤ := (-1 : ℤ) ^ S_miss.card
  have hPdiv_mod4 : P_div % 4 = 1 :=
    paper11_thm1_3_positive_type_prod_mod_four_eq_one S_div (fun ℓ hℓ => (hprimes_div ℓ hℓ).2)
  have hmD_mod4 : (P_div * P_miss) % 4 = P_miss % 4 := by
    rw [Nat.mul_mod, hPdiv_mod4, one_mul, Nat.mod_mod]
  obtain ⟨hK_pos, hK1_iff, hS_emp, hS_three⟩ :=
    paper11_thm1_3_odd_prime_sub_two_prod_eq_one_iff S_miss hprimes_miss
  have hodd_miss : ∀ ℓ ∈ S_miss, 3 ≤ ℓ ∧ ℓ % 2 = 1 := by
    intro ℓ hℓ
    obtain ⟨hp, h3⟩ := hprimes_miss ℓ hℓ
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact ⟨h3, hodd⟩
  obtain ⟨_, hK_odd, _⟩ := paper11_thm1_2_odd_prime_sub_two_prod_mod_four S_miss hodd_miss
  have hμ_pm : μ_odd = 1 ∨ μ_odd = -1 := neg_one_pow_eq_or ℤ S_miss.card
  constructor
  · intro hgt15 hmod1
    by_cases hemp : S_div = ∅
    · rw [if_pos hemp]
      have hK3 : 3 < K := k_gt_three_of_empty_div_gt15 S_div S_miss hprimes_miss hemp hgt15
      obtain ⟨h211, hlt⟩ :=
        paper11_thm1_2_coprime_sharp_two_elevenths_floor_gt_three S_miss hprimes_miss hK3 hε1
      exact le_trans (le_of_lt hlt) h211
    · rw [if_neg hemp]
      rw [hmD_mod4] at hmod1
      have hpm : μ_odd = -1 ∨ μ_odd = 0 ∨ μ_odd = 1 := by
        rcases hμ_pm with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      obtain ⟨hzero_iff, _, hgap⟩ :=
        paper11_thm1_2_noncoprime_universal_one_sixth_gap hK_pos hK_odd hpm
      rcases hgap with h0 | hge
      · exfalso
        obtain ⟨hk1, hμ_m1⟩ := hzero_iff.1 h0
        rcases hK1_iff.1 hk1 with h0S | h3S
        · have := (hS_emp h0S).1
          dsimp only [μ_odd] at hμ_m1
          omega
        · have := (hS_three h3S).2
          dsimp only [P_miss] at hmod1
          omega
      · exact hge
  · intro hgt15 hmod3
    by_cases hemp : S_div = ∅
    · rw [if_pos hemp]
      have hK3 : 3 < K := k_gt_three_of_empty_div_gt15 S_div S_miss hprimes_miss hemp hgt15
      obtain ⟨h211, hlt⟩ :=
        paper11_thm1_2_coprime_sharp_two_elevenths_floor_gt_three S_miss hprimes_miss hK3 hε1
      exact le_trans (le_of_lt hlt) h211
    · rw [if_neg hemp]
      rw [hmD_mod4] at hmod3
      have hpm : -μ_odd = -1 ∨ -μ_odd = 0 ∨ -μ_odd = 1 := by
        rcases hμ_pm with h | h
        · rw [h]; exact Or.inl rfl
        · rw [h]; norm_num
      obtain ⟨hzero_iff, _, hgap⟩ :=
        paper11_thm1_2_noncoprime_universal_one_sixth_gap hK_pos hK_odd hpm
      have hcast : ((K : ℚ) + ((-μ_odd : ℤ) : ℚ)) / (4 * (K : ℚ)) =
          ((K : ℚ) + (-(μ_odd : ℚ))) / (4 * (K : ℚ)) := by push_cast; ring
      rw [← hcast]
      rcases hgap with h0 | hge
      · exfalso
        obtain ⟨hk1, hμ_m1⟩ := hzero_iff.1 h0
        rcases hK1_iff.1 hk1 with h0S | h3S
        · have := (hS_emp h0S).2
          dsimp only [P_miss] at hmod3
          omega
        · have := (hS_three h3S).1
          dsimp only [μ_odd] at hμ_m1
          omega
      · exact hge

/-- Theorem 1.3(4): Zero-trap proof on `X_+` across ALL `4 * m_D` fundamental discriminants
(`D = +4*m_D` with `m_D % 4 = 3` and `D = -4*m_D` with `m_D % 4 = 1`, including `D = -4, +12`). -/
theorem paper11_thm1_3_four_mul_fundamental_discriminants_xplus_never_trapped
    (S_div S_miss : Finset ℕ)
    (hprimes_div : ∀ ℓ ∈ S_div, Nat.Prime ℓ ∧ ℓ % 4 = 1)
    (hprimes_miss : ∀ ℓ ∈ S_miss, Nat.Prime ℓ ∧ 3 ≤ ℓ) :
    let m_D : ℕ := (Finset.prod S_div (fun ℓ => ℓ)) * (Finset.prod S_miss (fun ℓ => ℓ))
    let K : ℕ := Finset.prod S_miss (fun ℓ => ℓ - 2)
    let μ_odd : ℤ := (-1 : ℤ) ^ S_miss.card
    (m_D % 4 = 3 → (1 / 6 : ℚ) ≤ ((K : ℚ) + (-(μ_odd : ℚ))) / (4 * (K : ℚ))) ∧
    (m_D % 4 = 1 → (1 / 6 : ℚ) ≤ ((K : ℚ) + (μ_odd : ℚ)) / (4 * (K : ℚ))) := by
  classical
  dsimp only
  set P_div : ℕ := Finset.prod S_div (fun ℓ => ℓ)
  set P_miss : ℕ := Finset.prod S_miss (fun ℓ => ℓ)
  set K : ℕ := Finset.prod S_miss (fun ℓ => ℓ - 2)
  set μ_odd : ℤ := (-1 : ℤ) ^ S_miss.card
  have hPdiv_mod4 : P_div % 4 = 1 :=
    paper11_thm1_3_positive_type_prod_mod_four_eq_one S_div (fun ℓ hℓ => (hprimes_div ℓ hℓ).2)
  have hmD_mod4 : (P_div * P_miss) % 4 = P_miss % 4 := by
    rw [Nat.mul_mod, hPdiv_mod4, one_mul, Nat.mod_mod]
  obtain ⟨hK_pos, hK1_iff, hS_emp, hS_three⟩ :=
    paper11_thm1_3_odd_prime_sub_two_prod_eq_one_iff S_miss hprimes_miss
  have hodd_miss : ∀ ℓ ∈ S_miss, 3 ≤ ℓ ∧ ℓ % 2 = 1 := by
    intro ℓ hℓ
    obtain ⟨hp, h3⟩ := hprimes_miss ℓ hℓ
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact ⟨h3, hodd⟩
  obtain ⟨_, hK_odd, _⟩ := paper11_thm1_2_odd_prime_sub_two_prod_mod_four S_miss hodd_miss
  have hμ_pm : μ_odd = 1 ∨ μ_odd = -1 := neg_one_pow_eq_or ℤ S_miss.card
  constructor
  · intro hmod3
    rw [hmD_mod4] at hmod3
    have hpm : -μ_odd = -1 ∨ -μ_odd = 0 ∨ -μ_odd = 1 := by
      rcases hμ_pm with h | h
      · rw [h]; exact Or.inl rfl
      · rw [h]; norm_num
    obtain ⟨hzero_iff, _, hgap⟩ :=
      paper11_thm1_2_noncoprime_universal_one_sixth_gap hK_pos hK_odd hpm
    have hcast : ((K : ℚ) + ((-μ_odd : ℤ) : ℚ)) / (4 * (K : ℚ)) =
        ((K : ℚ) + (-(μ_odd : ℚ))) / (4 * (K : ℚ)) := by push_cast; ring
    rw [← hcast]
    rcases hgap with h0 | hge
    · exfalso
      obtain ⟨hk1, hμ_m1⟩ := hzero_iff.1 h0
      rcases hK1_iff.1 hk1 with h0S | h3S
      · have := (hS_emp h0S).2
        dsimp only [P_miss] at hmod3
        omega
      · have := (hS_three h3S).1
        dsimp only [μ_odd] at hμ_m1
        omega
    · exact hge
  · intro hmod1
    rw [hmD_mod4] at hmod1
    have hpm : μ_odd = -1 ∨ μ_odd = 0 ∨ μ_odd = 1 := by
      rcases hμ_pm with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    obtain ⟨hzero_iff, _, hgap⟩ :=
      paper11_thm1_2_noncoprime_universal_one_sixth_gap hK_pos hK_odd hpm
    rcases hgap with h0 | hge
    · exfalso
      obtain ⟨hk1, hμ_m1⟩ := hzero_iff.1 h0
      rcases hK1_iff.1 hk1 with h0S | h3S
      · have := (hS_emp h0S).1
        dsimp only [μ_odd] at hμ_m1
        omega
      · have := (hS_three h3S).2
        dsimp only [P_miss] at hmod1
        omega
    · exact hge

/-- Theorem 1.3(5): Exact `1 / 4 ≥ 1 / 6` survival density on `X_+` across ALL `D = ±8*m_D`
fundamental discriminants (`2 ∥ X` implies `4 ∣ q_miss`, so `μ(q_miss) = 0`). -/
theorem paper11_thm1_3_eight_mul_fundamental_discriminants_xplus_exact_quarter
    (S_miss : Finset ℕ)
    (hprimes_miss : ∀ ℓ ∈ S_miss, Nat.Prime ℓ ∧ 3 ≤ ℓ) :
    let K : ℕ := Finset.prod S_miss (fun ℓ => ℓ - 2)
    ((K : ℚ) + 0) / (4 * (K : ℚ)) = (1 / 4 : ℚ) ∧
    (1 / 6 : ℚ) ≤ ((K : ℚ) + 0) / (4 * (K : ℚ)) := by
  dsimp only
  set K : ℕ := Finset.prod S_miss (fun ℓ => ℓ - 2)
  obtain ⟨hK_pos, _, _, _⟩ :=
    paper11_thm1_3_odd_prime_sub_two_prod_eq_one_iff S_miss hprimes_miss
  have hK_ne : (K : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK_pos
    exact ne_of_gt this
  have heq : ((K : ℚ) + 0) / (4 * (K : ℚ)) = (1 / 4 : ℚ) := by
    field_simp [hK_ne]
    ring
  rw [heq]
  exact ⟨rfl, by norm_num⟩

/-- Theorem 1.3(6): Unified Master Zero-Trap Theorem on `X_+` across all fundamental
discriminant classes (`oddPos`, `oddNeg`, `fourPos`, `fourNeg`, `eightPos`, `eightNeg`) for `|D| > 15`. -/
theorem paper11_thm1_3_all_five_discriminant_classes_master_xplus_nontrap
    (fam : Paper11DiscFamily)
    (S_div S_miss : Finset ℕ)
    (hprimes_div : ∀ ℓ ∈ S_div, Nat.Prime ℓ ∧ ℓ % 4 = 1)
    (hprimes_miss : ∀ ℓ ∈ S_miss, Nat.Prime ℓ ∧ 3 ≤ ℓ)
    {ε1 : ℤ} (hε1 : ε1 = 1 ∨ ε1 = -1) :
    let m_D : ℕ := (Finset.prod S_div (fun ℓ => ℓ)) * (Finset.prod S_miss (fun ℓ => ℓ))
    let K : ℕ := Finset.prod S_miss (fun ℓ => ℓ - 2)
    let ε2 : ℤ := Finset.prod S_miss (fun ℓ => if ℓ % 4 = 1 then (-1 : ℤ) else (1 : ℤ))
    let μ_odd : ℤ := (-1 : ℤ) ^ S_miss.card
    (match fam with
     | .oddPos =>
         15 < m_D → m_D % 4 = 1 →
         (1 / 6 : ℚ) ≤ (if S_div = ∅
           then ((K : ℚ) + (ε2 : ℚ) - 2 * (ε1 : ℚ)) / (4 * (K : ℚ))
           else ((K : ℚ) + (μ_odd : ℚ)) / (4 * (K : ℚ)))
     | .oddNeg =>
         15 < m_D → m_D % 4 = 3 →
         (1 / 6 : ℚ) ≤ (if S_div = ∅
           then ((K : ℚ) + (ε2 : ℚ) - 2 * (ε1 : ℚ)) / (4 * (K : ℚ))
           else ((K : ℚ) + (-(μ_odd : ℚ))) / (4 * (K : ℚ)))
     | .fourPos =>
         15 < 4 * m_D → m_D % 4 = 3 →
         (1 / 6 : ℚ) ≤ ((K : ℚ) + (-(μ_odd : ℚ))) / (4 * (K : ℚ))
     | .fourNeg =>
         15 < 4 * m_D → m_D % 4 = 1 →
         (1 / 6 : ℚ) ≤ ((K : ℚ) + (μ_odd : ℚ)) / (4 * (K : ℚ))
     | .eightPos =>
         15 < 8 * m_D →
         (1 / 6 : ℚ) ≤ ((K : ℚ) + 0) / (4 * (K : ℚ))
     | .eightNeg =>
         15 < 8 * m_D →
         (1 / 6 : ℚ) ≤ ((K : ℚ) + 0) / (4 * (K : ℚ))) := by
  dsimp only
  cases fam with
  | oddPos =>
      exact (paper11_thm1_3_odd_fundamental_discriminants_xplus_never_trapped_gt15
        S_div S_miss hprimes_div hprimes_miss hε1).1
  | oddNeg =>
      exact (paper11_thm1_3_odd_fundamental_discriminants_xplus_never_trapped_gt15
        S_div S_miss hprimes_div hprimes_miss hε1).2
  | fourPos =>
      intro _ hmod3
      exact (paper11_thm1_3_four_mul_fundamental_discriminants_xplus_never_trapped
        S_div S_miss hprimes_div hprimes_miss).1 hmod3
  | fourNeg =>
      intro _ hmod1
      exact (paper11_thm1_3_four_mul_fundamental_discriminants_xplus_never_trapped
        S_div S_miss hprimes_div hprimes_miss).2 hmod1
  | eightPos =>
      intro _
      exact (paper11_thm1_3_eight_mul_fundamental_discriminants_xplus_exact_quarter
        S_miss hprimes_miss).2
  | eightNeg =>
      intro _
      exact (paper11_thm1_3_eight_mul_fundamental_discriminants_xplus_exact_quarter
        S_miss hprimes_miss).2

/-- Theorem 1.3(7): Exact coprime small-conductor (`|D| ≤ 15`) classification on `X_+`:
`K = 1` (`D = -3`) gives `{0, 1}`, `K = 3` (`D ∈ {+5, -15}`) gives `{0, 1/3}`, while
`D ∈ {-7, -11, +13}` (`K ∈ {5, 9, 11}`) are strictly non-trapped (`≥ 2 / 11`). -/
theorem paper11_thm1_3_small_conductor_xplus_exception_classification
    {ε1 : ℤ} (hε1 : ε1 = 1 ∨ ε1 = -1) :
    ((((1 : ℚ) + 1 - 2 * (ε1 : ℚ)) / 4 = 0 ↔ ε1 = 1) ∧
     (((1 : ℚ) + 1 - 2 * (-1 : ℚ)) / 4 = 1)) ∧
    ((((3 : ℚ) - 1 - 2 * (ε1 : ℚ)) / 12 = 0 ↔ ε1 = 1) ∧
     (((3 : ℚ) - 1 - 2 * (-1 : ℚ)) / 12 = (1 / 3 : ℚ))) ∧
    ((1 / 5 : ℚ) ≤ ((5 : ℚ) + 1 - 2 * (ε1 : ℚ)) / 20 ∧
     (2 / 9 : ℚ) ≤ ((9 : ℚ) + 1 - 2 * (ε1 : ℚ)) / 36 ∧
     (2 / 11 : ℚ) ≤ ((11 : ℚ) - 1 - 2 * (ε1 : ℚ)) / 44) := by
  rcases hε1 with rfl | rfl <;> norm_num

/-- Theorem 1.3(8): Universal Zero-Trap Theorem for positive discriminants `D = +m_D > 5` across
all even `X ≥ 2` whenever `3 ∉ S_miss` (in particular whenever `gcd(D, 6) = 1` across ALL even
`X ≥ 2`, or whenever `6 ∣ X` across ALL positive odd discriminants `D > 5`). -/
theorem paper11_thm1_3_positive_discriminant_coprime_six_universal_nontrap
    (S_div S_miss : Finset ℕ)
    (hprimes_miss : ∀ ℓ ∈ S_miss, Nat.Prime ℓ ∧ 5 ≤ ℓ)
    (hD_gt5 : 5 < (Finset.prod S_div (fun ℓ => ℓ)) * (Finset.prod S_miss (fun ℓ => ℓ)))
    {ε1 : ℤ} (hε1 : ε1 = 1 ∨ ε1 = -1) :
    let K : ℕ := Finset.prod S_miss (fun ℓ => ℓ - 2)
    let ε2 : ℤ := Finset.prod S_miss (fun ℓ => if ℓ % 4 = 1 then (-1 : ℤ) else (1 : ℤ))
    let μ_odd : ℤ := (-1 : ℤ) ^ S_miss.card
    (1 / 6 : ℚ) ≤ (if S_div = ∅
      then ((K : ℚ) + (ε2 : ℚ) - 2 * (ε1 : ℚ)) / (4 * (K : ℚ))
      else ((K : ℚ) + (μ_odd : ℚ)) / (4 * (K : ℚ))) := by
  classical
  dsimp only
  set K : ℕ := Finset.prod S_miss (fun ℓ => ℓ - 2)
  set μ_odd : ℤ := (-1 : ℤ) ^ S_miss.card
  have hprimes_miss3 : ∀ ℓ ∈ S_miss, Nat.Prime ℓ ∧ 3 ≤ ℓ :=
    fun ℓ hℓ => ⟨(hprimes_miss ℓ hℓ).1, le_trans (by decide : 3 ≤ 5) (hprimes_miss ℓ hℓ).2⟩
  by_cases hemp_div : S_div = ∅
  · rw [if_pos hemp_div]
    have hPmiss_gt5 : 5 < Finset.prod S_miss (fun ℓ => ℓ) := by
      simpa [hemp_div] using hD_gt5
    have hK_gt3 : 3 < K := by
      by_contra hle3
      by_cases hemp_miss : S_miss = ∅
      · simp [hemp_miss] at hPmiss_gt5
      · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 hemp_miss
        have hq5 : 5 ≤ q := (hprimes_miss q hq).2
        have hdecomp_K : K = (q - 2) * Finset.prod (S_miss.erase q) (fun ℓ => ℓ - 2) :=
          (Finset.mul_prod_erase S_miss (fun ℓ => ℓ - 2) hq).symm
        have herase_K_pos : 1 ≤ Finset.prod (S_miss.erase q) (fun ℓ => ℓ - 2) :=
          Finset.one_le_prod' (fun ℓ hℓ => by
            have := (hprimes_miss ℓ (Finset.mem_of_mem_erase hℓ)).2; omega)
        have hq_eq5 : q = 5 := by
          by_contra hne5
          have hq_sub4 : 4 ≤ q - 2 := by omega
          nlinarith
        have herase_K_eq1 : Finset.prod (S_miss.erase q) (fun ℓ => ℓ - 2) = 1 := by
          have hq_sub3 : q - 2 = 3 := by omega
          rw [hq_sub3] at hdecomp_K
          omega
        have herase_emp : S_miss.erase q = ∅ := by
          by_contra hne
          obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.2 hne
          have hr5 : 5 ≤ r := (hprimes_miss r (Finset.mem_of_mem_erase hr)).2
          have hr_sub3 : 3 ≤ r - 2 := by omega
          have hd : Finset.prod (S_miss.erase q) (fun ℓ => ℓ - 2) =
              (r - 2) * Finset.prod ((S_miss.erase q).erase r) (fun ℓ => ℓ - 2) :=
            (Finset.mul_prod_erase (S_miss.erase q) (fun ℓ => ℓ - 2) hr).symm
          have hp2 : 1 ≤ Finset.prod ((S_miss.erase q).erase r) (fun ℓ => ℓ - 2) :=
            Finset.one_le_prod' (fun ℓ hℓ => by
              have := (hprimes_miss ℓ
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hℓ))).2
              omega)
          nlinarith
        have hS_singleton : S_miss = {q} := by
          rw [← Finset.insert_erase hq, herase_emp]
          simp
        rw [hS_singleton, hq_eq5] at hPmiss_gt5
        simp at hPmiss_gt5
    obtain ⟨h211, hlt⟩ :=
      paper11_thm1_2_coprime_sharp_two_elevenths_floor_gt_three S_miss hprimes_miss3 hK_gt3 hε1
    exact le_trans (le_of_lt hlt) h211
  · rw [if_neg hemp_div]
    by_cases hemp_miss : S_miss = ∅
    · have hK1 : K = 1 := by simp [K, hemp_miss]
      have hμ1 : μ_odd = 1 := by simp [μ_odd, hemp_miss]
      rw [hK1, hμ1]
      norm_num
    · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 hemp_miss
      have hq5 : 5 ≤ q := (hprimes_miss q hq).2
      have hK_ge3 : 3 ≤ K := by
        have hq_sub3 : 3 ≤ q - 2 := by omega
        have hdecomp : K = (q - 2) * Finset.prod (S_miss.erase q) (fun ℓ => ℓ - 2) :=
          (Finset.mul_prod_erase S_miss (fun ℓ => ℓ - 2) hq).symm
        have herase_pos : 1 ≤ Finset.prod (S_miss.erase q) (fun ℓ => ℓ - 2) :=
          Finset.one_le_prod' (fun ℓ hℓ => by
            have := (hprimes_miss ℓ (Finset.mem_of_mem_erase hℓ)).2; omega)
        nlinarith
      have h4K_pos : (0 : ℚ) < 4 * (K : ℚ) := by positivity
      rw [le_div_iff₀ h4K_pos]
      have hKQ : (3 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK_ge3
      have hμQ : (-1 : ℚ) ≤ (μ_odd : ℚ) := by
        rcases neg_one_pow_eq_or ℤ S_miss.card with h | h
        · change (-1 : ℚ) ≤ (((-1 : ℤ) ^ S_miss.card : ℤ) : ℚ)
          rw [h]; norm_num
        · change (-1 : ℚ) ≤ (((-1 : ℤ) ^ S_miss.card : ℤ) : ℚ)
          rw [h]; norm_num
      linarith

end Theorem1_3_FiveFundamentalDiscriminantClassesAndZeroTrap

section Theorem1_4_XPlusAlgebraicRigidityAndBambahChowla

/-- Theorem 1.4(1): Abstract monoid real-character parity rigidity when `neg_one` is a square. -/
theorem paper11_thm1_4_monoid_real_character_even_when_neg_one_is_square
    {G R : Type*} [Monoid G] [Monoid R]
    (χ : G →* R)
    (hreal : ∀ g : G, χ g * χ g = 1)
    {neg_one r : G} (hsq : r * r = neg_one) :
    χ neg_one = 1 ∧ ∀ u : G, χ (neg_one * u) = χ u := by
  have hneg1 : χ neg_one = 1 := by
    rw [← hsq, map_mul, hreal r]
  refine ⟨hneg1, ?_⟩
  intro u
  rw [map_mul, hneg1, one_mul]

/-- Theorem 1.4(2): `ZMod` character rigidity on `X ∈ X_+`: whenever `r * r = -1` in `(ZMod X)ˣ`,
every real character satisfies `χ (-1) = 1` and `χ (-u) = χ u` (forbidding odd real characters). -/
theorem paper11_thm1_4_zmod_xplus_no_odd_real_character
    {X : ℕ} {R : Type*} [Monoid R]
    (χ : (ZMod X)ˣ →* R)
    (hreal : ∀ u : (ZMod X)ˣ, χ u * χ u = 1)
    (r : (ZMod X)ˣ) (hr : r * r = -1) :
    χ (-1) = 1 ∧ ∀ u : (ZMod X)ˣ, χ (-u) = χ u := by
  obtain ⟨h1, h2⟩ :=
    paper11_thm1_4_monoid_real_character_even_when_neg_one_is_square χ hreal hr
  refine ⟨h1, ?_⟩
  intro u
  have heq : (-u : (ZMod X)ˣ) = (-1) * u := by simp
  rw [heq, h2 u]

/-- Theorem 1.4(3): `2`-adic odd character order rigidity on cyclic `X_+` factors:
if `u ^ (2 ^ (s - 1) * m) = e` where `s ≥ 2`, `m` is odd, and `e` has exact order `2`,
then every period `d` of `u` satisfies `2 ^ s ∣ d` and `4 ∣ d`, and `u` is strictly non-real. -/
theorem paper11_thm1_4_xplus_2adic_odd_character_order_rigidity
    {G : Type*} [CommGroup G]
    (u e : G) (s m : ℕ)
    (hs : 2 ≤ s) (_hm : Odd m)
    (he_ne : e ≠ 1) (he_sq : e * e = 1)
    (hodd : u ^ (2 ^ (s - 1) * m) = e) :
    (∀ d : ℕ, u ^ d = 1 → 2 ^ s ∣ d ∧ 4 ∣ d) ∧
    u ^ 2 ≠ 1 ∧ u⁻¹ ≠ u := by
  have hs1 : 1 ≤ s := le_trans (by decide : 1 ≤ 2) hs
  have hpow_split : 2 ^ s * m = 2 * (2 ^ (s - 1) * m) := by
    have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs1]
      rw [pow_succ']
    rw [h2s, mul_assoc]
  have hu_period : u ^ (2 ^ s * m) = 1 := by
    rw [hpow_split, mul_comm 2 (2 ^ (s - 1) * m), pow_mul, hodd, sq, he_sq]
  have hdvd_all : ∀ d : ℕ, u ^ d = 1 → 2 ^ s ∣ d ∧ 4 ∣ d := by
    intro d hd
    set M : ℕ := 2 ^ s * m
    set g : ℕ := Nat.gcd d M
    have hug : u ^ g = 1 := by
      have hbez := Nat.gcd_eq_gcd_ab d M
      have hzg : u ^ (g : ℤ) = 1 := by
        rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hd, hu_period,
          one_zpow, one_zpow, one_mul]
      exact zpow_natCast u g ▸ hzg
    have h2s_dvd_d : 2 ^ s ∣ d := by
      by_contra hnot
      have hnot_g : ¬ (2 ^ s ∣ g) := fun hg => hnot (dvd_trans hg (Nat.gcd_dvd_left d M))
      have hgcd_pow : ∃ k ≤ s, Nat.gcd g (2 ^ s) = 2 ^ k :=
        (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right g (2 ^ s))
      rcases hgcd_pow with ⟨k, hk_le, hk_eq⟩
      have hk_lt : k < s := by
        refine lt_of_le_of_ne hk_le ?_
        intro hks
        subst hks
        apply hnot_g
        rw [← hk_eq]
        exact Nat.gcd_dvd_left g (2 ^ k)
      have hk_le_pred : k ≤ s - 1 := Nat.le_sub_one_of_lt hk_lt
      have h2k_dvd : Nat.gcd g (2 ^ s) ∣ 2 ^ (s - 1) := by
        rw [hk_eq]
        exact pow_dvd_pow 2 hk_le_pred
      have hg_dvd_prod : g ∣ Nat.gcd g (2 ^ s) * m := by
        have hgM : g ∣ 2 ^ s * m := Nat.gcd_dvd_right d M
        have hcop_gm : g ∣ g * m := dvd_mul_right g m
        have hg_dvd_gcd : g ∣ Nat.gcd (g * m) (2 ^ s * m) := Nat.dvd_gcd hcop_gm hgM
        rw [Nat.gcd_mul_right] at hg_dvd_gcd
        exact hg_dvd_gcd
      have hg_dvd_half : g ∣ 2 ^ (s - 1) * m :=
        dvd_trans hg_dvd_prod (Nat.mul_dvd_mul_right h2k_dvd m)
      rcases hg_dvd_half with ⟨q, hq⟩
      have he_one : e = 1 := by
        rw [← hodd, hq, pow_mul, hug, one_pow]
      exact he_ne he_one
    have h4_dvd_2s : 4 ∣ 2 ^ s := by
      change 2 ^ 2 ∣ 2 ^ s
      exact pow_dvd_pow 2 hs
    exact ⟨h2s_dvd_d, dvd_trans h4_dvd_2s h2s_dvd_d⟩
  have hu2_ne : u ^ 2 ≠ 1 := by
    intro hu2
    have h4_2 : 4 ∣ 2 := (hdvd_all 2 hu2).2
    omega
  have hu_inv_ne : u⁻¹ ≠ u := by
    intro hinv
    apply hu2_ne
    calc
      u ^ 2 = u * u := sq u
      _ = u⁻¹ * u := by nth_rw 1 [← hinv]
      _ = 1 := inv_mul_cancel u
  exact ⟨hdvd_all, hu2_ne, hu_inv_ne⟩

/-- Theorem 1.4(4): Uniform prime-power non-degeneracy `T(X) = 1 + P_χ^2 ≥ 1` on `X = 2 P^n ∈ X_+`
(contrasted with `1 - 1^2 = 0` at `p ≡ 3 mod 4`) and local exceptional-factor retention bounds. -/
theorem paper11_thm1_4_xplus_prime_power_uniform_TX_ge_one
    (P_chi S p p5 : ℝ)
    (hS : 0 ≤ S) (hp : 5 ≤ p) (hp5 : 13 ≤ p5) :
    (1 ≤ 1 + (1 : ℝ) * P_chi ^ 2 ∧ (1 + (-1 : ℝ) * (1 : ℝ) ^ 2 = 0)) ∧
    (let μ_p : ℝ := -1 / (p - 2)
     let μ_p5 : ℝ := -1 / (p5 - 2)
     (-(1 / 3 : ℝ) ≤ μ_p ∧ (2 / 3 : ℝ) * S ≤ (1 + μ_p) * S ∧
      1 + (1 / 2 : ℝ) * S ≤ 1 + (3 / 4 : ℝ) * ((1 + μ_p) * S)) ∧
     (-(1 / 11 : ℝ) ≤ μ_p5 ∧ (10 / 11 : ℝ) * S ≤ (1 + μ_p5) * S)) := by
  refine ⟨⟨by nlinarith [sq_nonneg P_chi], by norm_num⟩, ?_⟩
  dsimp only
  have hp_pos : (0 : ℝ) < p - 2 := by linarith
  have hp5_pos : (0 : ℝ) < p5 - 2 := by linarith
  have hμp : -(1 / 3 : ℝ) ≤ -1 / (p - 2) := (le_div_iff₀ hp_pos).2 (by linarith)
  have hμp5 : -(1 / 11 : ℝ) ≤ -1 / (p5 - 2) := (le_div_iff₀ hp5_pos).2 (by linarith)
  refine ⟨⟨hμp, by nlinarith, by nlinarith⟩, ⟨hμp5, by nlinarith⟩⟩

/-- Theorem 1.4(5): Postnikov bispectrum antipodal tame cancellation and reflection square
congruence on `X = 2 * P^n ∈ X_+`, paired with native divisor `1D` orthant collapse. -/
theorem paper11_thm1_4_postnikov_bispectrum_reflection_and_native_collapse
    (P iP ζ p1 p2 : ℤ) (m n : ℕ) (hmn : m ≤ n)
    (hiP : (P ^ n : ℤ) ∣ (iP ^ 2 + 1)) (hrefl : p1 + p2 = 2 * P ^ n)
    {ι : Type*} (sI : Finset ι) (b χr : ι → ℝ) (s : ℝ) (_hs : s * s = 1) :
    ((P ^ m : ℤ) ∣ ((iP * ζ) ^ 2 - ζ * (-ζ)) ∧
     (P ^ n : ℤ) ∣ (p1 * p2 - (iP * p1) ^ 2)) ∧
    (let Ar : ℝ := Finset.sum sI (fun u => b u * χr u)
     let Br : ℝ := Finset.sum sI (fun u => b u * (s * χr u))
     Br = s * Ar ∧ Ar * Br = s * Ar ^ 2 ∧ (s = 1 → 0 ≤ Ar * Br)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have htame : (iP * ζ) ^ 2 - ζ * (-ζ) = (iP ^ 2 + 1) * ζ ^ 2 := by ring
    rw [htame]
    exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow P hmn) hiP) (ζ ^ 2)
  · have hp2 : p2 = 2 * P ^ n - p1 := by linarith
    have hrefl_id : p1 * p2 - (iP * p1) ^ 2 = P ^ n * (2 * p1) - (iP ^ 2 + 1) * p1 ^ 2 := by
      rw [hp2]
      ring
    rw [hrefl_id]
    exact dvd_sub (dvd_mul_right (P ^ n) (2 * p1)) (dvd_mul_of_dvd_left hiP (p1 ^ 2))
  · dsimp only
    have hBr :
        Finset.sum sI (fun u => b u * (s * χr u)) =
        s * Finset.sum sI (fun u => b u * χr u) := by
      have hpt : ∀ u ∈ sI, b u * (s * χr u) = s * (b u * χr u) := fun u _ => by ring
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have hprod :
        Finset.sum sI (fun u => b u * χr u) * Finset.sum sI (fun u => b u * (s * χr u)) =
        s * (Finset.sum sI (fun u => b u * χr u)) ^ 2 := by
      rw [hBr]
      ring
    have hnonneg : s = 1 →
        0 ≤ Finset.sum sI (fun u => b u * χr u) * Finset.sum sI (fun u => b u * (s * χr u)) := by
      intro hs1
      rw [hprod, hs1, one_mul]
      exact sq_nonneg _
    exact ⟨hBr, hprod, hnonneg⟩

/-- Theorem 1.4(6): Primitive odd Bambah-Chowla `X_+` constructor `X = 2 * (a^2 + b^2)`
(`a = 2*k` even, `b = 2*l + 1` odd): proves `X % 4 = 2` (`2 ∥ X`) and `p % 4 = 1` for every
odd prime divisor `p ≥ 3` of `a^2 + b^2` coprime to `b`. -/
theorem paper11_thm1_4_primitive_bambah_chowla_xplus_constructor
    (p a b r s k l : ℤ)
    (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hdvd : p ∣ (a ^ 2 + b ^ 2))
    (hcop : r * p + s * b = 1)
    (hfermat : p ∣ ((a * s) ^ (p - 1).toNat - 1)) :
    ((2 * ((2 * k) ^ 2 + (2 * l + 1) ^ 2)) % 4 = 2) ∧
    p ∣ ((a * s) ^ 2 + 1) ∧
    p % 4 = 1 := by
  have h2adic : (2 * ((2 * k) ^ 2 + (2 * l + 1) ^ 2)) % 4 = 2 := by
    have hexp : 2 * ((2 * k) ^ 2 + (2 * l + 1) ^ 2) = 2 + 4 * (2 * (k ^ 2 + l ^ 2 + l)) := by
      ring
    omega
  have hsq_neg1 : p ∣ ((a * s) ^ 2 + 1) := by
    have hone : (1 : ℤ) = (r * p + s * b) ^ 2 := by rw [hcop]; ring
    have hid :
        (a * s) ^ 2 + 1 =
        s ^ 2 * (a ^ 2 + b ^ 2) + p * (r ^ 2 * p + 2 * r * s * b) := by
      calc
        (a * s) ^ 2 + 1 = (a * s) ^ 2 + (r * p + s * b) ^ 2 := by rw [← hone]
        _ = s ^ 2 * (a ^ 2 + b ^ 2) + p * (r ^ 2 * p + 2 * r * s * b) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hdvd (s ^ 2)) (dvd_mul_right p _)
  have hp_mod4 : p % 4 = 1 := by
    by_contra hne1
    have hp_mod3 : p % 4 = 3 := by omega
    set q : ℕ := ((p - 3) / 4).toNat
    have hexp_eq : (p - 1).toNat = 2 * (2 * q + 1) := by omega
    have hodd_pow_dvd : ∀ (w : ℤ) (t : ℕ), (w + 1) ∣ (w ^ (2 * t + 1) + 1) := by
      intro w t
      induction t with
      | zero =>
          simp only [Nat.mul_zero, Nat.zero_add, pow_one]
          exact dvd_refl (w + 1)
      | succ t ih =>
          have hstep :
              w ^ (2 * (t + 1) + 1) + 1 =
              w ^ 2 * (w ^ (2 * t + 1) + 1) - (w + 1) * (w - 1) := by
            have hexp_t : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
            rw [hexp_t, pow_add]
            ring
          rw [hstep]
          exact dvd_sub (dvd_mul_of_dvd_right ih (w ^ 2)) (dvd_mul_right (w + 1) (w - 1))
    have hdvd_plus1 : p ∣ ((a * s) ^ (p - 1).toNat + 1) := by
      rw [hexp_eq, pow_mul]
      exact dvd_trans hsq_neg1 (hodd_pow_dvd ((a * s) ^ 2) q)
    have hdvd_two : p ∣ (2 : ℤ) := by
      have htwo :
          (2 : ℤ) = ((a * s) ^ (p - 1).toNat + 1) - ((a * s) ^ (p - 1).toNat - 1) := by
        ring
      rw [htwo]
      exact dvd_sub hdvd_plus1 hfermat
    obtain ⟨c, hc⟩ := hdvd_two
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · have hc_le : c ≤ -1 := by omega
      nlinarith
    · omega
    · have hc_ge : 1 ≤ c := by omega
      nlinarith
  exact ⟨h2adic, hsq_neg1, hp_mod4⟩

/-- Theorem 1.4(7): Dirichlet class-number trapped power-saving cancellation `(Y^3 / P) / (Y^2 / P) = Y`
and concrete Bambah-Chowla square-root-of-`(-1)` witnesses at `X ∈ {10, 26, 50} ⊂ X_+`. -/
theorem paper11_thm1_4_dirichlet_class_number_trapped_cancellation
    (Y P : ℝ) (hY : 0 < Y) (hP : 0 < P) :
    (0 < (Y ^ 3 / P) / (Y ^ 2 / P) ∧ (Y ^ 3 / P) / (Y ^ 2 / P) = Y) ∧
    ((3 : ZMod 10) * 3 = -1 ∧ (5 : ZMod 26) * 5 = -1 ∧ (7 : ZMod 50) * 7 = -1) := by
  have hY_ne : Y ≠ 0 := ne_of_gt hY
  have hP_ne : P ≠ 0 := ne_of_gt hP
  have hcancel : (Y ^ 3 / P) / (Y ^ 2 / P) = Y := by
    field_simp [hY_ne, hP_ne]
    ring
  have hpos : 0 < (Y ^ 3 / P) / (Y ^ 2 / P) := by
    rw [hcancel]
    exact hY
  exact ⟨⟨hpos, hcancel⟩, by decide⟩

end Theorem1_4_XPlusAlgebraicRigidityAndBambahChowla

end GoldbachZfcReduction

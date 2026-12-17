module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open MeasureTheory

noncomputable section

namespace spectral_character_approximation.triangle_wave_identity

def swap_flag (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2

theorem identity_case_t_lt_one_fifth {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * swap_flag (2 * t) + swap_flag t + swap_flag (5 * t) - 2 * swap_flag (3 * t) - swap_flag (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have product_term_definition : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [swap_flag, Int.fract, product_term_definition]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 0 (by push_cast; linarith) (by push_cast; linarith),
    F 4 0 (by push_cast; linarith) (by push_cast; linarith),
    F 5 0 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem identity_case_one_fifth_le_t_lt_one_fourth {t : ℝ} (h0 : 1 / 5 ≤ t) (h1 : t < 1 / 4) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * swap_flag (2 * t) + swap_flag t + swap_flag (5 * t) - 2 * swap_flag (3 * t) - swap_flag (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have product_term_definition : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [swap_flag, Int.fract, product_term_definition]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 0 (by push_cast; linarith) (by push_cast; linarith),
    F 4 0 (by push_cast; linarith) (by push_cast; linarith),
    F 5 1 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem identity_case_one_fourth_le_t_lt_one_third {t : ℝ} (h0 : 1 / 4 ≤ t) (h1 : t < 1 / 3) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * swap_flag (2 * t) + swap_flag t + swap_flag (5 * t) - 2 * swap_flag (3 * t) - swap_flag (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have product_term_definition : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [swap_flag, Int.fract, product_term_definition]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 0 (by push_cast; linarith) (by push_cast; linarith),
    F 4 1 (by push_cast; linarith) (by push_cast; linarith),
    F 5 1 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem identity_case_one_third_le_t_lt_two_fifths {t : ℝ} (h0 : 1 / 3 ≤ t) (h1 : t < 2 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * swap_flag (2 * t) + swap_flag t + swap_flag (5 * t) - 2 * swap_flag (3 * t) - swap_flag (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have product_term_definition : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [swap_flag, Int.fract, product_term_definition]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 1 (by push_cast; linarith) (by push_cast; linarith),
    F 5 1 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem identity_case_two_fifths_le_t_lt_half {t : ℝ} (h0 : 2 / 5 ≤ t) (h1 : t < 1 / 2) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * swap_flag (2 * t) + swap_flag t + swap_flag (5 * t) - 2 * swap_flag (3 * t) - swap_flag (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have product_term_definition : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [swap_flag, Int.fract, product_term_definition]
  rw [F 2 0 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 1 (by push_cast; linarith) (by push_cast; linarith),
    F 5 2 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem identity_case_half_le_t_lt_three_fifths {t : ℝ} (h0 : 1 / 2 ≤ t) (h1 : t < 3 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * swap_flag (2 * t) + swap_flag t + swap_flag (5 * t) - 2 * swap_flag (3 * t) - swap_flag (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have product_term_definition : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [swap_flag, Int.fract, product_term_definition]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 2 (by push_cast; linarith) (by push_cast; linarith),
    F 5 2 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem identity_case_three_fifths_le_t_lt_two_thirds {t : ℝ} (h0 : 3 / 5 ≤ t) (h1 : t < 2 / 3) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * swap_flag (2 * t) + swap_flag t + swap_flag (5 * t) - 2 * swap_flag (3 * t) - swap_flag (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have product_term_definition : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [swap_flag, Int.fract, product_term_definition]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 1 (by push_cast; linarith) (by push_cast; linarith),
    F 4 2 (by push_cast; linarith) (by push_cast; linarith),
    F 5 3 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem identity_case_two_thirds_le_t_lt_three_fourths {t : ℝ} (h0 : 2 / 3 ≤ t) (h1 : t < 3 / 4) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * swap_flag (2 * t) + swap_flag t + swap_flag (5 * t) - 2 * swap_flag (3 * t) - swap_flag (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have product_term_definition : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [swap_flag, Int.fract, product_term_definition]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 2 (by push_cast; linarith) (by push_cast; linarith),
    F 4 2 (by push_cast; linarith) (by push_cast; linarith),
    F 5 3 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem identity_case_three_fourths_le_t_lt_four_fifths {t : ℝ} (h0 : 3 / 4 ≤ t) (h1 : t < 4 / 5) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * swap_flag (2 * t) + swap_flag t + swap_flag (5 * t) - 2 * swap_flag (3 * t) - swap_flag (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have product_term_definition : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [swap_flag, Int.fract, product_term_definition]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 2 (by push_cast; linarith) (by push_cast; linarith),
    F 4 3 (by push_cast; linarith) (by push_cast; linarith),
    F 5 3 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem identity_case_four_fifths_le_t_lt_one {t : ℝ} (h0 : 4 / 5 ≤ t) (h1 : t < 1) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * swap_flag (2 * t) + swap_flag t + swap_flag (5 * t) - 2 * swap_flag (3 * t) - swap_flag (4 * t) := by
  have F : ∀ (k : ℝ) (m : ℤ), (m : ℝ) ≤ k * t → k * t < m + 1 → ⌊k * t⌋ = m :=
    fun k m h h' => Int.floor_eq_iff.mpr ⟨h, h'⟩
  have product_term_definition : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  simp only [swap_flag, Int.fract, product_term_definition]
  rw [F 2 1 (by push_cast; linarith) (by push_cast; linarith),
    F 3 2 (by push_cast; linarith) (by push_cast; linarith),
    F 4 3 (by push_cast; linarith) (by push_cast; linarith),
    F 5 4 (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

theorem identity_on_unit_interval {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    max 0 (1 - 2 * |3 * t - 1 - ⌊2 * t⌋| - |4 * t - 1 - 2 * ⌊2 * t⌋|) / 2 =
      2 * swap_flag (2 * t) + swap_flag t + swap_flag (5 * t) - 2 * swap_flag (3 * t) - swap_flag (4 * t) := by
  rcases lt_or_ge t (1 / 5) with c | c
  · exact identity_case_t_lt_one_fifth (by linarith) c
  rcases lt_or_ge t (1 / 4) with c | c
  · exact identity_case_one_fifth_le_t_lt_one_fourth (by linarith) c
  rcases lt_or_ge t (1 / 3) with c | c
  · exact identity_case_one_fourth_le_t_lt_one_third (by linarith) c
  rcases lt_or_ge t (2 / 5) with c | c
  · exact identity_case_one_third_le_t_lt_two_fifths (by linarith) c
  rcases lt_or_ge t (1 / 2) with c | c
  · exact identity_case_two_fifths_le_t_lt_half (by linarith) c
  rcases lt_or_ge t (3 / 5) with c | c
  · exact identity_case_half_le_t_lt_three_fifths (by linarith) c
  rcases lt_or_ge t (2 / 3) with c | c
  · exact identity_case_three_fifths_le_t_lt_two_thirds (by linarith) c
  rcases lt_or_ge t (3 / 4) with c | c
  · exact identity_case_two_thirds_le_t_lt_three_fourths (by linarith) c
  rcases lt_or_ge t (4 / 5) with c | c
  · exact identity_case_three_fourths_le_t_lt_four_fifths (by linarith) c
  exact identity_case_four_fifths_le_t_lt_one c h1

theorem identity_all_reals (y : ℝ) :
    max 0 (1 - 2 * |3 * y - 1 - ⌊2 * y⌋ - ⌊y⌋| - |4 * y - 1 - 2 * ⌊2 * y⌋|) / 2 =
      2 * swap_flag (2 * y) + swap_flag y + swap_flag (5 * y) - 2 * swap_flag (3 * y) - swap_flag (4 * y) := by
  have hs : ∀ k : ℤ, swap_flag ((k : ℝ) * y) = swap_flag ((k : ℝ) * Int.fract y) := by
    intro k
    unfold swap_flag
    have e : (k : ℝ) * y = k * Int.fract y + ((k * ⌊y⌋ : ℤ) : ℝ) := by
      push_cast; unfold Int.fract; ring
    rw [e, Int.fract_add_intCast]
  have h2 : ⌊2 * y⌋ = ⌊2 * Int.fract y⌋ + 2 * ⌊y⌋ := by
    rw [show 2 * y = 2 * Int.fract y + ((2 * ⌊y⌋ : ℤ) : ℝ) by push_cast; unfold Int.fract; ring,
      Int.floor_add_intCast]
  have hy : swap_flag y = swap_flag (Int.fract y) := by unfold swap_flag; rw [Int.fract_fract]
  have s2 := hs 2
  have main_theorem_chain_2_main_implication_chains := hs 3
  have main_theorem_chain_3_main_implication_chains := hs 4
  have hypotheses_implication_chain := hs 5
  push_cast at s2 main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains hypotheses_implication_chain
  have eval_rename_sum_inr_eq_aeval_map : 3 * y - 1 - (⌊2 * y⌋ : ℝ) - ⌊y⌋ = 3 * Int.fract y - 1 - ⌊2 * Int.fract y⌋ := by
    rw [h2]; push_cast; unfold Int.fract; ring
  have bounded_rational_projection_from_linear_map : 4 * y - 1 - 2 * (⌊2 * y⌋ : ℝ) = 4 * Int.fract y - 1 - 2 * ⌊2 * Int.fract y⌋ := by
    rw [h2]; push_cast; unfold Int.fract; ring
  rw [eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain, hy]
  exact identity_on_unit_interval (Int.fract_nonneg y) (Int.fract_lt_one y)

theorem triangle_wave_bounds (t : ℝ) : 0 ≤ swap_flag t ∧ swap_flag t ≤ 1 / 8 := by
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  unfold swap_flag
  constructor <;> nlinarith [sq_nonneg (2 * Int.fract t - 1)]

theorem triangle_wave_measurable : Measurable swap_flag := by
  unfold swap_flag
  exact Measurable.div_const (Measurable.mul measurable_fract (measurable_const.sub measurable_fract)) 2

theorem triangle_wave_composition_interval_integrable (χ a b : ℝ) : IntervalIntegrable (fun x => swap_flag (χ / x)) volume a b := by
  have hm : Measurable (fun x : ℝ => swap_flag (χ / x)) :=
    triangle_wave_measurable.comp (measurable_const.div measurable_id)
  have hb : ∀ x : ℝ, ‖swap_flag (χ / x)‖ ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := triangle_wave_bounds (χ / x)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    linarith
  constructor <;>
    exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm.aestronglyMeasurable
      (ae_of_all _ hb)

theorem integral_substitution_scaled {χ : ℝ} (hχ : 0 < χ) :
    ∫ x in (0 : ℝ)..χ, swap_flag (χ / x) = χ * ∫ s in (0 : ℝ)..1, swap_flag (1 / s) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := χ)
    (fun s => swap_flag (1 / s)) (inv_ne_zero hχ.ne')
  simp only [mul_zero, inv_mul_cancel₀ hχ.ne', inv_inv, smul_eq_mul] at h
  rw [← h]
  congr 1
  funext x
  congr 1
  field_simp

theorem integral_from_chi_to_one_closed_form {χ : ℝ} (hχ : 0 < χ) (h1 : χ ≤ 1) :
    ∫ x in χ..1, swap_flag (χ / x) = (χ ^ 2 - χ * Real.log χ - χ) / 2 := by
  have hpos : ∀ x ∈ Set.uIcc χ 1, 0 < x := fun x hx => by
    rw [Set.uIcc_of_le h1] at hx
    exact lt_of_lt_of_le hχ hx.1
  have heq : Set.EqOn (fun x => swap_flag (χ / x)) (fun x => (χ * x⁻¹ + χ ^ 2 * (-(x ^ 2)⁻¹)) / 2)
      (Set.uIcc χ 1) := by
    intro x hx
    have hx0 := hpos x hx
    rw [Set.uIcc_of_le h1] at hx
    have hle : χ / x ≤ 1 := (div_le_one hx0).mpr hx.1
    simp only [swap_flag]
    rcases hle.eq_or_lt with he | hlt
    · have hxe : x = χ := by
        field_simp at he
        linarith
      subst hxe
      rw [div_self hχ.ne']
      simp
      field_simp
      ring
    · rw [Int.fract_eq_self.mpr ⟨div_nonneg hχ.le hx0.le, hlt⟩]
      field_simp
      ring
  rw [intervalIntegral.integral_congr heq]
  have hd : ∀ x ∈ Set.uIcc χ 1, HasDerivAt (fun x => (χ * Real.log x + χ ^ 2 * x⁻¹) / 2)
      ((χ * x⁻¹ + χ ^ 2 * (-(x ^ 2)⁻¹)) / 2) x := fun x hx => by
    have hx0 := (hpos x hx).ne'
    exact (((Real.hasDerivAt_log hx0).const_mul χ).add
      ((hasDerivAt_inv hx0).const_mul (χ ^ 2))).div_const 2
  have hc : ContinuousOn (fun x : ℝ => (χ * x⁻¹ + χ ^ 2 * (-(x ^ 2)⁻¹)) / 2) (Set.uIcc χ 1) := by
    apply ContinuousOn.div_const
    apply ContinuousOn.add
    · exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx => (hpos x hx).ne')
    · apply continuousOn_const.mul
      apply ContinuousOn.neg
      exact ((continuous_pow 2).continuousOn).inv₀ fun x hx => pow_ne_zero 2 (hpos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp only [Real.log_one]
  field_simp
  ring

theorem integral_zero_to_one_decomposition {χ : ℝ} (hχ : 0 < χ) (h1 : χ ≤ 1) :
    ∫ x in (0 : ℝ)..1, swap_flag (χ / x) =
      χ * (∫ s in (0 : ℝ)..1, swap_flag (1 / s)) + (χ ^ 2 - χ * Real.log χ - χ) / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (triangle_wave_composition_interval_integrable χ 0 χ) (triangle_wave_composition_interval_integrable χ χ 1),
    integral_substitution_scaled hχ, integral_from_chi_to_one_closed_form hχ h1]


end spectral_character_approximation.triangle_wave_identity

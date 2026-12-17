module
public import Proofs.threshold_count_depth_bound
public import Proofs.depth_integral_bounds
public import Proofs.smooth_cutoff_kernel_2
public import Proofs.antitone_integral_sandwich

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.CoefficientData

open additive_combinatorics_sieve.iterate_step_gap_bounds MeasureTheory Set additive_combinatorics_sieve.antitone_integral_sandwich_2
open scoped ENNReal

def scaled_depth_param (B₁ A a : ℕ) : ℝ := a * six_log_four_b_plus_one B₁ / A

theorem depth_sum_approximation_error {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : 0 < A) {μ : ℝ} (hμ : 0 < μ) :
    |six_log_four_b_plus_one B₁ / A * ∑ a ∈ Finset.Icc 1 A, depth (four_times_b_plus_one B₁) (scaled_depth_param B₁ A a) μ / μ -
        four_times_b_plus_one B₁ / 96 * smooth_cutoff_kernel μ| ≤
      (1 + four_times_b_plus_one B₁ * six_log_four_b_plus_one B₁ / A) * min 1 (1 / μ) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have h_m_le_12 : (12 : ℝ) ≤ (four_times_b_plus_one B₁ : ℝ) := by
    have : (2 : ℝ) ≤ B₁ := by exact_mod_cast hB₁
    simp only [four_times_b_plus_one]; push_cast; linarith
  have hm : (0 : ℝ) < four_times_b_plus_one B₁ := by linarith
  have nonvanishing_log_representation : 0 < Real.log (four_times_b_plus_one B₁ : ℝ) := Real.log_pos (by linarith)
  have sym_implies : 0 < six_log_four_b_plus_one B₁ := by unfold six_log_four_b_plus_one; positivity
  have log_four_b_bound : Real.log (four_times_b_plus_one B₁ : ℝ) ≤ six_log_four_b_plus_one B₁ := by unfold six_log_four_b_plus_one; linarith
  have hf : Antitone fun c => depth (four_times_b_plus_one B₁) c μ := depth_antitone_in_mu hm μ
  have rational_in_zmultiples_implies_zero : ∀ c, 0 ≤ depth (four_times_b_plus_one B₁) c μ := fun c => ENNReal.toReal_nonneg
  set h := six_log_four_b_plus_one B₁ / A with h_witt_eq
  have hh : 0 ≤ h := by positivity
  have h_remaining_8 : (A : ℝ) * h = six_log_four_b_plus_one B₁ := by rw [h_witt_eq]; field_simp
  obtain ⟨hR1, valuation_compat⟩ := antitone_integral_sum_sandwich hf hh A
  rw [h_remaining_8] at hR1 valuation_compat
  set F : ℕ → ℝ := fun k => depth (four_times_b_plus_one B₁) ((k : ℝ) * h) μ with hF
  set T := ∑ k ∈ Finset.range A, F (k + 1) with hT
  have composed_bound_ge_one : h * T ≤ ∫ c in (0 : ℝ)..six_log_four_b_plus_one B₁, depth (four_times_b_plus_one B₁) c μ := hR1
  have h_telescope_result : ∑ k ∈ Finset.range A, F k = T + F 0 - F A := by
    have := Finset.sum_range_sub' F A
    rw [Finset.sum_sub_distrib] at this
    linarith
  have h_valuation_compat : ∫ c in (0 : ℝ)..six_log_four_b_plus_one B₁, depth (four_times_b_plus_one B₁) c μ ≤ h * (T + F 0 - F A) := by
    rw [← h_telescope_result]; exact valuation_compat
  have hF0 : F 0 ≤ (four_times_b_plus_one B₁ : ℝ) * min μ 1 / 8 := by
    simp only [hF]; exact depth_bound_x hm hμ
  have h_analytic_5 : 0 ≤ F A := rational_in_zmultiples_implies_zero _
  have hint := depth_integrable hm hμ
  have hsplit : ∫ c in Ioi 0, depth (four_times_b_plus_one B₁) c μ =
      (∫ c in (0 : ℝ)..six_log_four_b_plus_one B₁, depth (four_times_b_plus_one B₁) c μ) +
        ∫ c in Ioi (six_log_four_b_plus_one B₁), depth (four_times_b_plus_one B₁) c μ := by
    rw [intervalIntegral.integral_of_le sym_implies.le, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi sym_implies.le)),
      Ioc_union_Ioi_eq_Ioi sym_implies.le]
  have cons_inj_pair : 0 ≤ ∫ c in Ioi (six_log_four_b_plus_one B₁), depth (four_times_b_plus_one B₁) c μ :=
    setIntegral_nonneg measurableSet_Ioi (fun c _ => rational_in_zmultiples_implies_zero c)
  have h_decomp_3 := depth_tail_integral_bound (by linarith : (1 : ℝ) ≤ four_times_b_plus_one B₁) hμ log_four_b_bound
  have h_sum_bound_12 := depth_integral_closed_form hm hμ
  rw [← identity_y_times_f μ] at h_sum_bound_12
  have hsum : ∑ a ∈ Finset.Icc 1 A, depth (four_times_b_plus_one B₁) (scaled_depth_param B₁ A a) μ / μ = T / μ := by
    rw [← Finset.sum_div, sum_Icc_eq_sum_range_shift_antitone_integral_sandwich]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF, scaled_depth_param, h_witt_eq]
    congr 1; push_cast; ring
  rw [hsum]
  have exists_orthogonal_nilpotent_element : min 1 (1 / μ) = min μ 1 / μ := by rw [← min_div_div_right hμ.le, div_self hμ.ne']
  have h_deg : (four_times_b_plus_one B₁ : ℝ) * six_log_four_b_plus_one B₁ / A = four_times_b_plus_one B₁ * h := by rw [h_witt_eq]; ring
  rw [exists_orthogonal_nilpotent_element, h_deg]
  have v_le_bound_expr : |h * T - μ * ((four_times_b_plus_one B₁ : ℝ) / 96 * smooth_cutoff_kernel μ)| ≤
      (1 + four_times_b_plus_one B₁ * h) * min μ 1 := by
    have e : μ * ((four_times_b_plus_one B₁ : ℝ) / 96 * smooth_cutoff_kernel μ) = ∫ c in Ioi 0, depth (four_times_b_plus_one B₁) c μ := by
      rw [h_sum_bound_12]; ring
    rw [e, hsplit, abs_le]
    have hp : 0 ≤ (four_times_b_plus_one B₁ : ℝ) * h * min μ 1 := by positivity
    have h_inductive_result_2 : h * F 0 ≤ h * ((four_times_b_plus_one B₁ : ℝ) * min μ 1 / 8) := mul_le_mul_of_nonneg_left hF0 hh
    have hf_nonneg : 0 ≤ h * F A := mul_nonneg hh h_analytic_5
    have e2 : h * (T + F 0 - F A) = h * T + h * F 0 - h * F A := by ring
    have g_inverse_lipschitz : (1 + (four_times_b_plus_one B₁ : ℝ) * h) * min μ 1 = min μ 1 + (four_times_b_plus_one B₁ : ℝ) * h * min μ 1 := by ring
    have eventually_property_c_at_top : h * ((four_times_b_plus_one B₁ : ℝ) * min μ 1 / 8) = (four_times_b_plus_one B₁ : ℝ) * h * min μ 1 / 8 := by ring
    rw [g_inverse_lipschitz]
    constructor <;> linarith
  have bounded_height_and_index_main_implication : h * (T / μ) - (four_times_b_plus_one B₁ : ℝ) / 96 * smooth_cutoff_kernel μ =
      (h * T - μ * ((four_times_b_plus_one B₁ : ℝ) / 96 * smooth_cutoff_kernel μ)) / μ := by
    field_simp
  rw [bounded_height_and_index_main_implication, abs_div, abs_of_pos hμ, mul_div_assoc']
  exact div_le_div_of_nonneg_right v_le_bound_expr hμ.le

theorem sum_approximation_error_depth_threshold_counting {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : four_times_b_plus_one B₁ ≤ A) {μ : ℝ}
    (hμ : 0 < μ) :
    |six_log_four_b_plus_one B₁ / A * ∑ a ∈ Finset.Icc 1 A, (threshold_time B₁ (scaled_depth_param B₁ A a) μ : ℝ) -
        four_times_b_plus_one B₁ / 96 * smooth_cutoff_kernel μ| ≤ 7 * six_log_four_b_plus_one B₁ + 1 := by
  have h_m_le_12 := four_times_b_plus_one_lower_bound_twelve hB₁
  have h_twenty_over_r_lt_a : (four_times_b_plus_one B₁ : ℝ) ≤ A := by exact_mod_cast hA
  have hA' : (0 : ℝ) < A := by linarith
  have h_poly_coeff_nonneg : 0 < A := by exact_mod_cast hA'
  have sym_implies := six_log_four_b_plus_one_positive hB₁
  have key := depth_sum_approximation_error hB₁ h_poly_coeff_nonneg hμ
  have log_height_bound_2 : ∀ a ∈ Finset.Icc 1 A,
      depth (four_times_b_plus_one B₁) (scaled_depth_param B₁ A a) μ / μ ≤ threshold_time B₁ (scaled_depth_param B₁ A a) μ ∧
        (threshold_time B₁ (scaled_depth_param B₁ A a) μ : ℝ) ≤ depth (four_times_b_plus_one B₁) (scaled_depth_param B₁ A a) μ / μ + 6 := by
    intro a _
    have hc : 0 ≤ scaled_depth_param B₁ A a := by unfold scaled_depth_param; positivity
    have h1 := depth_upper_bound_via_clamped_count hB₁ hc hμ
    have h2 := clamped_count_lower_bound_on_depth hB₁ hc hμ
    constructor
    · rw [div_le_iff₀ hμ]; linarith
    · rw [div_add' _ _ _ hμ.ne', le_div_iff₀ hμ]; linarith
  set valuation_structure_valuation_growth_bounds_2 := ∑ a ∈ Finset.Icc 1 A, depth (four_times_b_plus_one B₁) (scaled_depth_param B₁ A a) μ / μ with h_prime_2
  set L := ∑ a ∈ Finset.Icc 1 A, (threshold_time B₁ (scaled_depth_param B₁ A a) μ : ℝ) with hL
  have hs1 : valuation_structure_valuation_growth_bounds_2 ≤ L := Finset.sum_le_sum fun a ha => (log_height_bound_2 a ha).1
  have pfaffian_as_determinant_of_submatrix : L ≤ valuation_structure_valuation_growth_bounds_2 + A * 6 := by
    have := Finset.sum_le_sum fun a ha => (log_height_bound_2 a ha).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at this
    exact this
  set Ω := six_log_four_b_plus_one B₁ with h_omega_3
  have hc1 : Ω / A * valuation_structure_valuation_growth_bounds_2 ≤ Ω / A * L := mul_le_mul_of_nonneg_left hs1 (by positivity)
  have norm_inv_two_complex_le_one : Ω / A * L ≤ Ω / A * valuation_structure_valuation_growth_bounds_2 + 6 * Ω := by
    have := mul_le_mul_of_nonneg_left pfaffian_as_determinant_of_submatrix (by positivity : 0 ≤ Ω / A)
    have e : Ω / A * (valuation_structure_valuation_growth_bounds_2 + A * 6) = Ω / A * valuation_structure_valuation_growth_bounds_2 + 6 * Ω := by field_simp
    linarith
  have base_expansion_le : min 1 (1 / μ) ≤ 1 := min_le_left _ _
  have h_optimal_center_2 : 0 ≤ min 1 (1 / μ) := le_min zero_le_one (by positivity)
  have h_is_unit : (four_times_b_plus_one B₁ : ℝ) * Ω / A ≤ Ω := by
    rw [div_le_iff₀ hA']; nlinarith
  have hE : (1 + (four_times_b_plus_one B₁ : ℝ) * Ω / A) * min 1 (1 / μ) ≤ 1 + Ω := by
    have h0 : 0 ≤ (four_times_b_plus_one B₁ : ℝ) * Ω / A := by positivity
    nlinarith
  rw [abs_le] at key ⊢
  constructor <;> linarith [key.1, key.2]

end additive_combinatorics_sieve.CoefficientData

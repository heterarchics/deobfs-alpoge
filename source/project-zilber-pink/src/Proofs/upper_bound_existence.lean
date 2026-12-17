module
public import Proofs.threshold_field_existence
public import Proofs.eventual_field_threshold
public import Proofs.module_extension_rank_preserving
public import Proofs.reduction_step_commute
public import Proofs.height_bound_threshold
public import Proofs.eventual_threshold
public import Proofs.field_ext_reduction
public import Proofs.valuation_lipschitz_support
public import Proofs.eventual_perturbation_property

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem exists_upper_bound_for_c0 (c₀ : ℝ) : ∃ (supported_by_K_only : ℝ) (m0 : ℕ), c₀ ≤ supported_by_K_only ∧ entropy_admissibility h supported_by_K_only m0 := by
  obtain ⟨c1, h1⟩ := h.field_eventual_property
  obtain ⟨c2, h2⟩ := h.uniform_measure_on_symmetric_interval
  obtain ⟨abs_le_one_cases, h3⟩ := h.eventual_property_h_field_ext_reduction_map_2
  obtain ⟨main_result_step_three, h4⟩ := h.eventually_h
  obtain ⟨linear_bound_coefficient, h5⟩ := h.eventual_property_existence
  obtain ⟨main_result_final, reduction_coordinate_height_dichotomy⟩ := h.existence_of_threshold_field_ext_reduction_map
  obtain ⟨main_classification_result, h7⟩ := h.eventually_holds_above_threshold
  obtain ⟨secondary_classification_result, z_sub_x_ne_zero⟩ := h.eventually_h_holds
  obtain ⟨combined_symplectic_specialization_result, h_sub_ne_zero⟩ := h.eventually_height_bound_field_ext_reduction_map
  obtain ⟨weight_bound_via_dp_holds, eval_sum_result⟩ := h.eventually_property_field_ext_reduction_map_2
  obtain ⟨parameter_growth_conditions_hold, hd_one_one⟩ := h.eventually_property_field_ext_reduction_map_3
  obtain ⟨m0, h_pow_le_22, hm0, h12⟩ := h.eventually_property_with_nat_param
  have hD : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m0 := Nat.cast_nonneg _
  have a0 := abs_nonneg c₀
  have ha := And.intro (And.intro (abs_nonneg c1) (abs_nonneg c2)) (And.intro (abs_nonneg abs_le_one_cases) (abs_nonneg main_result_step_three))
  have hb := And.intro (And.intro (abs_nonneg linear_bound_coefficient) (abs_nonneg main_result_final)) (And.intro (abs_nonneg main_classification_result) (abs_nonneg secondary_classification_result))
  have hc := And.intro (And.intro (abs_nonneg combined_symplectic_specialization_result) (abs_nonneg weight_bound_via_dp_holds)) (And.intro (abs_nonneg parameter_growth_conditions_hold) (abs_nonneg h_pow_le_22))
  obtain ⟨⟨a1, a2⟩, a3, a_le_t_minus_invR_times_J_with_Q⟩ := ha
  obtain ⟨⟨ackermann_bound_by_A, iterate_ack_four_le_ack_six⟩, a7, iterated_ackermann_bound_galois_descent_iterated_bounds⟩ := hb
  obtain ⟨⟨a_9_le_g_r, h_ackermann_bound_2⟩, a_pow_le_a_pow, h_pow_le_pow_4⟩ := hc
  set supported_by_K_only : ℝ := 100 + Fintype.card h.D + m0 + |c₀| + (|c1| + |c2| + |abs_le_one_cases| + |main_result_step_three| + |linear_bound_coefficient| + |main_result_final| + |main_classification_result| + |secondary_classification_result| + |combined_symplectic_specialization_result| +
    |weight_bound_via_dp_holds| + |parameter_growth_conditions_hold| + |h_pow_le_22|) with supported_by_k_3
  refine ⟨supported_by_K_only, m0, by linarith [le_abs_self c₀], ?_⟩
  exact
    { hundred := by linarith
      norm_le_total_norm := by linarith
      h_m0_pos_2 := hm0
      supported_by_k_only := by linarith
      ring_component_def := h1 supported_by_K_only (by linarith [le_abs_self c1])
      box := h2 supported_by_K_only (by linarith [le_abs_self c2])
      holds_scheme_height_bounds := h3 supported_by_K_only (by linarith [le_abs_self abs_le_one_cases])
      scaled_y0_plus_theta := h4 supported_by_K_only (by linarith [le_abs_self main_result_step_three])
      h_supported_by_k := h5  supported_by_K_only (by linarith [le_abs_self linear_bound_coefficient])
      node := reduction_coordinate_height_dichotomy supported_by_K_only (by linarith [le_abs_self main_result_final])
      approx_ext_supported := h7 supported_by_K_only (by linarith [le_abs_self main_classification_result])
      supported_by_k_2 := z_sub_x_ne_zero supported_by_K_only (by linarith [le_abs_self secondary_classification_result])
      goodReduction := h_sub_ne_zero supported_by_K_only (by linarith [le_abs_self combined_symplectic_specialization_result])
      cover := eval_sum_result supported_by_K_only (by linarith [le_abs_self weight_bound_via_dp_holds])
      house := hd_one_one supported_by_K_only (by linarith [le_abs_self parameter_growth_conditions_hold])
      short := h12 supported_by_K_only (by linarith [le_abs_self h_pow_le_22]) }

end masking_structure

end additive_combinatorics_sieve.Field

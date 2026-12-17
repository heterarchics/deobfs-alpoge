import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2
import Proofs.normed_cone_structure_laws
import Proofs.step_indicator_integral
import Proofs.submodule_vanishing_filter
import Proofs.admissible_group_action

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.compatible_shift_sequences
open bounded_height_framework_2.G (partition_block dimension_parameters)
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

theorem fixed_point_under_action {F' : Type} [Field F'] (B : admissible_structure_entropy_decomposition_determinant F') (g : exists_renaming_subgroup) {S : B.M.Sub Unit}
    (hS : (B.act.hom g).app Unit S = S) : B.sigma_fst_is_type_fn g (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) = step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun c => ?_)
  rw [admissible_structure_entropy_decomposition_determinant.admissible_smul_step_commutes, step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
  split_ifs
  · simp
  · exact hS
  · simp

theorem degree_bound_inequality_main_implication_chain_2 {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {K : growth_data_sorting_network_permutation_bounds d n} (hK : K.parameter_constraints_scaled_element_existence) {α : Type}
    (x : galois_setting α) (log_height_upper_bound_height_bounds_and_monotonicity : expression_node_count x ≤ K.Q) :
    (expression_node_count x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (expression_node_count x : ℝ) ≤ K.Q := by exact_mod_cast log_height_upper_bound_height_bounds_and_monotonicity
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (hK.q_pow_pos 32) (hK.q_pow_monotone (by norm_num))
  have inv_q_pow_pos : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 32 := one_div_pos.2 (hK.q_pow_pos 32)
  have h_inv_q_pow_31_pos : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.q_pow_pos 31)
  have e₂ : (expression_node_count x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (expression_node_count x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (expression_node_count x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.power_shift_identity 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 := hK.scaled_power_inequality_parameter_bounds_inequalities zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  rw [e₅]
  linarith

theorem main_result_107 : implication_chain_h_sieve_bilinear_intersection_axioms := by
  intro _ fix chain_2 implication_chain_j A d n ι _ _ K dep τ a hK hS V x hx log_height_upper_bound_height_bounds_and_monotonicity
  have hat : x.holds_free_lattice_evaluation fun i => a.growth_bounds_and_global_properties (V.val i) (V.submodule_family_from_aux i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    galois_setting.holds_free_lattice_evaluation.mono (fun i hi => ((implication_chain_j a hK hS V).2 i hi).1) hx
  have hc : expression_node_count x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.hundred_q_pow_i_le_q_pow_j_nat (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((expression_node_count x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨h_intro_93, total_coeff_degree, B, hB, h_ae_nonsingular⟩ := (chain_2 a hK hS).1 V.val V.submodule_family_from_aux _ _ x hat hc
  have hfix : a.submodule_invariance fun P E => x.eval fun i => V.submodule_family_from_aux i P E :=
    (fix a).2 V.submodule_family_from_aux x fun i => (fix a).1 _ _ _ _
  refine ⟨h_intro_93, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right hc' hK.mu_one_nonneg_parameter_bounds_inequalities), fun P hP theta_in_nonunits E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.D0_pos.le
    linarith
  obtain ⟨h_pow_bound_3, hd⟩ := h_ae_nonsingular P hP theta_in_nonunits
  refine ⟨(N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.eval fun i => V.submodule_family_from_aux i P E), fun h hh => ?_, ?_⟩
  · show (A.res P).sigma_fst_is_type_fn h _ = _
    rw [admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul, fixed_point_under_action _ h (hfix P hP h_pow_bound_3 E hE.1 h hh)]
  · rw [adelic_structure.proj_smul_x, entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, adelic_structure.map_commutes_with_sub_lift, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (A.red P (x.eval V.val))) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.eval fun i => V.submodule_family_from_aux i P E)) ^ 2 ≤
        (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.squared_distance_equals_bilinear_form]
      exact (hd E hE).trans (degree_bound_inequality_main_implication_chain_2 hK x log_height_upper_bound_height_bounds_and_monotonicity)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.q_pow_pos 15)).le
    have h₁ := dist_nonneg (x := step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (A.red P (x.eval V.val))) (y := step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.eval fun i => V.submodule_family_from_aux i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (A.red P (x.eval V.val))) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.eval fun i => V.submodule_family_from_aux i P E)) = δ at key h₁ ⊢
    nlinarith

end bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth

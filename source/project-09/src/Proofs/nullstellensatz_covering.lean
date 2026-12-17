import Proofs.hilbert_nullstellensatz_core
import Proofs.covering_system_tower_height

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem conditional_main_implication_hilbert_nullstellensatz_core (hf : existence_with_threshold_condition) (boolean_component_weight : implication_to_val_property) (hs : polynomial_evaluation_bound_hilbert_nullstellensatz_core) (hd_one_one : parameter_growth_conditions) : existence_of_val_satisfying_assignment := by
  intro ι κ φ _ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_49 Q J z ρ u g τ γ left_kernel_of_one_minus_eps hH
  have h_pos : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos Q) (tower_height_at_least_one k)) left_kernel_of_one_minus_eps
  obtain ⟨hz, hρ, hu⟩ := hH
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ negation_vector (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h h_pos
    linarith [(hz l).1], (hz l).2⟩
  obtain ⟨x, hA, hG, h_tau_eq⟩ := hf ι φ s k c1 matrix_divisibility_implies_subspace_preservation (by omega) main_result_49 g τ γ (fun j f => negation_vector (eval z (u j f)) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hu j hj).1 f).2.1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_pos.le, by
      rw [div_le_iff₀ h_pos]; linarith [((hu j hj).1 f).2.2.2]⟩, (hu j hj).2.2.1, (hu j hj).2.2.2⟩)
  exact ⟨x, boolean_component_weight hs hd_one_one ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_49 Q J z ρ u g τ γ x left_kernel_of_one_minus_eps ⟨hz, hρ, hu⟩ hA
    (fun i f hi => ((h_tau_eq i f).1 hi).2), hA, hG⟩

theorem general_finite_type_covering_system (h1 : spectrum_map_composition) (h_aeval_invariance : dimension_ratio_bound) (h1f : congruence_monotonicity_bound) (h2 : galois_ring_of_integers) (h_sz_bound : main_existence_statement_hilbert_nullstellensatz_core) (h_assignment_existence : existence_with_threshold_condition) (val_property_implication : implication_to_val_property) (h_20 : polynomial_evaluation_bound_hilbert_nullstellensatz_core) (h_sub_ne_zero : absolute_value_bounds_3) (eval_sum_result : weight_bound_inequality_hilbert_nullstellensatz_core) (combined_framework_bounds : main_implication_chain_hilbert_nullstellensatz_core)
    (hd_one_one : parameter_growth_conditions) : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), covering_system_property_hilbert_nullstellensatz_core ι κ φ n s k := by
  intro ι κ φ _ _ _ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_49
  obtain ⟨hk, hwf⟩ := h_sz_bound ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_49
  refine ⟨all_structs ι κ φ n s k, ?_, ?_⟩
  · intro T hT
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    exact ⟨hwf x, hk, le_rfl⟩
  · intro Q J z ρ u g τ γ left_kernel_of_one_minus_eps hH
    obtain ⟨x, hV, hF⟩ := conditional_main_implication_hilbert_nullstellensatz_core h_assignment_existence val_property_implication h_20 hd_one_one ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_49 Q J z ρ u g τ γ left_kernel_of_one_minus_eps hH
    refine ⟨make_struct ι κ φ n s k x, List.mem_map.2 ⟨x, by simp, rfl⟩, evaluate_y_over_D (s := s) (k := k) n z ρ u, hV, ?_⟩
    intro p _ N hp hN h_scaled_bound_5 hR
    exact combined_framework_bounds h1 h_aeval_invariance h1f h2 h_sub_ne_zero eval_sum_result hd_one_one ι κ φ n s k c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_49 z ρ u g τ γ x p N _ _
      (fun i f => negation_vector (eval z (u i f)) / J) (fun c => ⟨(hH.2.1 c).1.1, by rw [(hH.2.1 c).2]; exact dvd_zero _⟩)
      (fun j hj f => ((hH.2.2 j hj).1 f).1.1) hp hN h_scaled_bound_5 (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hF.2 hR hF.1

theorem opaque_relation_under_11_hypotheses (h1 : spectrum_map_composition) (h_aeval_invariance : dimension_ratio_bound) (h1f : congruence_monotonicity_bound) (h2 : galois_ring_of_integers) (h_sz_bound : main_existence_statement_hilbert_nullstellensatz_core) (h_assignment_existence : existence_with_threshold_condition) (val_property_implication : implication_to_val_property) (h_20 : polynomial_evaluation_bound_hilbert_nullstellensatz_core) (h_sub_ne_zero : absolute_value_bounds_3) (eval_sum_result : weight_bound_inequality_hilbert_nullstellensatz_core) (combined_framework_bounds : main_implication_chain_hilbert_nullstellensatz_core)
    (hd_one_one : parameter_growth_conditions) : cover_property_bounded_height_framework tower_height :=
  covering_system_implies_tower_height_bound (general_finite_type_covering_system h1 h_aeval_invariance h1f h2 h_sz_bound h_assignment_existence val_property_implication h_20 h_sub_ne_zero eval_sum_result combined_framework_bounds hd_one_one)

theorem opaque_relation_under_17_hypotheses (h1 : spectrum_map_composition) (h_aeval_invariance : dimension_ratio_bound) (h1f : congruence_monotonicity_bound) (h2 : galois_ring_of_integers) (h_sz_bound : main_existence_statement_hilbert_nullstellensatz_core) (h_assignment_existence : existence_with_threshold_condition) (val_property_implication : implication_to_val_property) (h_20 : polynomial_evaluation_bound_hilbert_nullstellensatz_core)
    (framework_chain : main_theorem_implication_hilbert_nullstellensatz_core) (h_intro_var_9 : product_in_ideal_class_proposition) (h_intro_var_6 : evaluation_membership_bounds_hilbert_nullstellensatz_core_3) (h_main_hypothesis_2 : monomial_case_step) (h_intro_var_22 : polynomial_power_case_step) (h_main_hypothesis_5 : linear_combination_correction_step) (eval_sum_result : weight_bound_inequality_hilbert_nullstellensatz_core) (combined_framework_bounds : main_implication_chain_hilbert_nullstellensatz_core) (hd_one_one : parameter_growth_conditions) :
    cover_property_bounded_height_framework tower_height :=
  opaque_relation_under_11_hypotheses h1 h_aeval_invariance h1f h2 h_sz_bound h_assignment_existence val_property_implication h_20 (framework_chain h1f hd_one_one h_intro_var_9 h_intro_var_6 h_main_hypothesis_2 h_intro_var_22 h_main_hypothesis_5) eval_sum_result combined_framework_bounds hd_one_one

end bounded_height_framework.hilbert_nullstellensatz_core

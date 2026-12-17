import Proofs.adic_linear_independence

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichmuller_coefficient_annihilator bounded_height_framework_2.algebraic_number_theory_minkowski MvPolynomial

theorem p_adic_linear_independence_from_hypotheses (h1 : linear_map_support_complement_property) (h2 : v_poly_map_commutes) (h3 : constant_coeff_preserved_witt_vector_frobenius_product) : p_adic_linear_independence_prop := by
  intro p _ ι _ _ dep c hc
  choose π₀ map_commutes_homogeneous_component_linear_forms_and_integrality_conditions pred_trace using fun (N : ℝ) (hN : N ≤ p) =>
    h1 p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) c hc N hN
  have independent_on_Z : ∀ N hN τ γ, (weight_ge_submodule_graded_ideal_witt_constructions_3 p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) τ γ).map (π₀ N hN) =
      dual_annihilator_of_submodule p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) N (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) τ γ) := fun N hN τ γ => by
    simpa only [weight_ge_submodule_graded_ideal_witt_constructions_3, weight_lt_submodule_graded_ideal_witt_constructions_2, weight_via_digit_sequence, weight_equals_digit_sum, not_le] using map_commutes_homogeneous_component_linear_forms_and_integrality_conditions N hN fun w => γ ≤ weight_value p dep τ w
  have hle : ∀ N hN τ γ, (weight_le_submodule_graded_ideal_witt_constructions_3 p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) τ γ).map (π₀ N hN) =
      dual_annihilator_of_submodule p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) N (weight_gt_submodule p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) τ γ) := fun N hN τ γ => by
    simpa only [weight_le_submodule_graded_ideal_witt_constructions_3, weight_gt_submodule, weight_via_digit_sequence, weight_equals_digit_sum, not_le] using map_commutes_homogeneous_component_linear_forms_and_integrality_conditions N hN fun w => weight_value p dep τ w ≤ γ
  have hlt : ∀ N hN, (weight_lt_submodule_graded_ideal_witt_constructions_3 p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← annihilator_of_small_support_is_top]
    simpa only [weight_lt_submodule_graded_ideal_witt_constructions_3, weight_ge_submodule_graded_ideal_witt_constructions_2, weight_via_digit_sequence, weight_equals_digit_sum, not_lt] using map_commutes_homogeneous_component_linear_forms_and_integrality_conditions N hN fun w => weight_value p dep 1 w < N
  have h_liminf_bound : ∀ (y : valuation_ring_structure p ι (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p)) N hN (T : Finset ι) (θ : ℝ),
      ((weight_le_submodule_graded_ideal_witt_constructions_3 p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) (indicator_function_graded_ideal_witt_constructions T) θ).map
          (LinearMap.mulLeft (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) (root_of_unity_product dep c (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) y))).map (π₀ N hN) =
        dual_annihilator_of_submodule p dep (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) N (comap_submodule_graded_ideal_witt_constructions dep (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) y (indicator_function_graded_ideal_witt_constructions T) θ) :=
    fun y N hN T θ => pred_trace N hN y _ _ (hle N hN _ θ)
  refine ⟨fun N => if hN : N ≤ p then π₀ N hN else 0, ⟨fun N hN => ?_, fun N hN => ?_, fun z => ?_,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩, fun y => ⟨h3 p dep c _ y hc.zero, fun N hN T θ => ?_⟩⟩
  · simp only [dite_eq_left hN]
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · simp only [dite_eq_left hN]
    exact kernel_of_weight_map _ (hlt N hN) ((independent_on_Z N hN 1 N).trans annihilator_of_large_support_is_bot)
  · rw [← h2 p dep c _ z]
    exact h3 p dep c _ _ hc.zero
  · simp only [dite_eq_left hN]
    rw [← h2 p dep c _ z]
    exact h_liminf_bound _ N hN T θ
  · simp only [dite_eq_left hN]
    exact independent_on_Z N hN τ γ
  · simp only [dite_eq_left hN]
    exact h_liminf_bound y N hN T θ

end bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product

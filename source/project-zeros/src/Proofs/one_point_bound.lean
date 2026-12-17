module
public import Proofs.witt_vector_modular_forms
public import Proofs.cone_integral_decomposition
public import Proofs.cofinite_commutation_pairing

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {ξ : encoding_function_type W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem one_point_infinity_bound (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (hc : antitone_finitely_supported (m + 1) c)
    {η : linear_recurrence_and_polynomial_bounds p W.M} (hη : mf_interpolation_conditions S ι hφ (X := X) (U := U) ξ c η) (hfc : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence c U)) :
    ∀ y, antitone_finitely_supported (m + 1) y → modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence y U) → approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U) →
      cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) ≤
        martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω)) η := by
  intro y hy hfy hgy
  obtain ⟨w, hsplit, h_nk_plus_k_bound, complex_sign_to_zmod2⟩ :=
    compatible_weight_decomposition.existence_of_compatible_weight_decomposition S ι hφ hU hUI ok hX hc hfc hy hfy hgy
  have hcst := compatible_weight_decomposition.commutation_pairing_step S ι hφ hU hUI ok hξ hX hc hη h_nk_plus_k_bound
  have height_product_bound_height_invariance_and_dependence := martingale_type_via_monotone_linear_growth.height_subadditivity_limit η OnePoint.infty (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero w
  rw [hη.eval_bound_eq, ← hsplit, hcst] at height_product_bound_height_invariance_and_dependence
  linarith

end spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds

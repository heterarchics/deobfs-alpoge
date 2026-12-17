module
public import Proofs.witt_vector_modular_forms
public import Proofs.transition_coefficient_identity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {ξ : encoding_function_type W (m + 1)} {c : Fin (0 + 1) → ℕ → ℝ≥0}

theorem at_zero_is_one {R : Type*} [CommRing R] (s : R) : binomial_lower_triangular_matrix 0 s = 1 := by
  ext i l
  fin_cases i
  fin_cases l
  simp [binomial_lower_triangular_matrix]

theorem existence_of_approximation_eta (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hξ : full_level_property S U lam m ξ)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (hc : antitone_finitely_supported (m + 1) c) :
    ∃ η : linear_recurrence_and_polynomial_bounds p W.M, mf_interpolation_conditions S ι hφ (X := X) (U := U) ξ c η := by
  have hL : uniform_random_variable (fun ω α => lift_to_zmod_power (p := p) (m := m) ι 0 α ω) := by
    have h := measurable_split_coordinates (p := p) (m := m) (ι := ι) (1 : transfer_structure_congruence p m) (0 + 1)
    simpa [lift_to_zmod_power, probabilistic_independence_bounds.no_bad_pair_up_to_r] using h
  have pair_shift_succ : ∀ (v : ZMod (p ^ (m + 1))) (z : Fin (0 + 1) → ZMod (p ^ (m + 1))), binomial_power_matrix v z = z := by
    intro v z
    simp [binomial_power_matrix, at_zero_is_one]
  have hst : ∀ n : ℕ, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) := fun _ =>
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a : mono_data 0, (∀ i, a i = 0) → ∀ v : ℤ,
      cone_with_integer_shift S (m + 1) a (fun ω α => lift_to_zmod_power ι 0 α ω) v = 0 := by
    intro a ha v
    have ha' : a = 0 := funext ha
    subst ha'
    simp only [cone_with_integer_shift, pair_shift_succ]
    have h := additive_combinatorics_sieve.Cone.smul_rational_approximation_construction S (A := fun _ : Fin (0 + 1) => (0 : ℕ → ℝ → ℝ≥0))
      (fun _ => hst (m + 1)) (0 : ℝ≥0) hL
    simpa using h
  have hdn : (mapped_polynomial_element hφ (X := X) 0).eval_composed_with_w_nonzero = 0 :=
    (cone_base_point_characterization (r := 0) S ι hφ hU hUI ok hX).1.trans (house_zero_eq_zero_house_function_and_theta_polynomials _ (fun i => by
      fin_cases i; simp) 0)
  have bound_monotone_exponent : (mapped_polynomial_element hφ (X := X) 0).up = 0 := by
    have h := cone_upper_bound_equality (r := 0) S ι hφ hU hUI ok hX
    rw [house_zero_eq_zero_house_function_and_theta_polynomials (constant_scalar_cone_sequence 0 (m + 1) (combined_subspace U)) (fun i => by simp [constant_scalar_cone_sequence]) 0,
      house_zero_eq_zero_house_function_and_theta_polynomials (decreasing_scalar_cone_sequence 0 (m + 1) (combined_subspace U)) (fun i => by simp [decreasing_scalar_cone_sequence]) 0, normed_smul_metric_space.op_zero_right] at h
    exact h
  refine ⟨martingale_type_via_monotone_linear_growth.c_of_sub_eval _ (witt_vector_mf_construction (U := U) (m := m) S ι c), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · show (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ _).residual_half_max ≠ ⊤
    rw [martingale_type_via_monotone_linear_growth.principal_norm_zero]
    exact ENNReal.zero_ne_top
  · intro s _
    have h := filtration_basis_expansion.transition_coefficient_identity (r := 0) S ι hU hUI hξ hc
    rw [at_zero_is_one] at h
    rw [martingale_type_via_monotone_linear_growth.principal_projection_identity, at_zero_is_one]
    exact h
  · rw [bound_monotone_exponent, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, hdn, normed_smul_metric_space.zero_cone_shift_subtraction_properties, neg_zero]
  · rw [hdn, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, bound_monotone_exponent, normed_smul_metric_space.zero_cone_shift_subtraction_properties, neg_zero]
  · rw [bound_monotone_exponent, hdn]
    simp [martingale_type_via_monotone_linear_growth.sup_value, martingale_type_via_monotone_linear_growth.principal_norm_zero]

end spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_approximation

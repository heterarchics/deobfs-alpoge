import Proofs.translation_data_existence
import Proofs.coprime_matrix_submodule
import Proofs.elliptic_mass_height
import Proofs.stepped_point_degree_decomposition
import Proofs.orthogonal_pair_projection

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.density_approximation_sieve

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space multivariate_polynomial_homogeneous.lattice_approximation

private theorem m_invariant_scaled_sum_identity (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    top_val n κ a = κ * ∑ l ∈ Finset.range n, (tag_of a l : ℝ) := by
  simp only [measure_minkowski_constructions.top_val, measure_minkowski_constructions.tag_of, NNReal.coe_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : (Finset.range n).filter (· ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [apply_ite NNReal.toReal, NNReal.coe_zero, mul_ite, mul_zero, ← Finset.sum_filter,
    this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

def difference_bounded : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → interleave_condition a a' →
    0 ≤ top_val n κ a - top_val n κ a' ∧ top_val n κ a - top_val n κ a' ≤ n * κ

theorem difference_bounded_proof : difference_bounded := by
  intro n κ a a' hκ hi
  simp only [m_invariant_scaled_sum_identity]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg fun l _ ↦ sub_nonneg.2 (mod_cast (hi l).1)), ?_⟩
  calc κ * ∑ l ∈ Finset.range n, ((tag_of a l : ℝ) - tag_of a' l)
      ≤ κ * ∑ _l ∈ Finset.range n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          sub_le_iff_le_add'.2 (mod_cast (hi l).2.1)) hκ
    _ = n * κ := by simp [mul_comm]

def filter_preserves_height_and_degree_density_approximation_sieve_2 : Prop :=
  ∀ {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_field_index} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : translation_data_structure Z α γ y ρ k N H π') {d : entropy_structure A} {n : ℕ}
        (S : siegel_lemma_data_multivariate_polynomial_homogeneous d n) (s : ℤ × ℤ),
    A.finite_step_range_condition y → F.valid_params_structure s → A.finite_step_range_condition (F.extract_z_component s) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (F.extract_z_component s) (k * ρ) ∧
        (F.extract_z_component s).step_mean = k * y.step_mean ∧
      d.D (F.extract_z_component s) ≤ F.height_bound_expression_translation_point_helpers S + (k * ρ : ℝ) ^ 2 * ht s

theorem filter_preserves_height_and_degree_density_approximation_sieve_3 : filter_preserves_height_and_degree_density_approximation_sieve_2 := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have hoff := key_property_holds F s hs
  have hR : F.construct_matrix_family_sieve_approximation_bounds_2.total_rank_sum = k * ρ := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, F.r_formula_explicit_invariants]
  have hz : ∀ v, F.construct_matrix_family_sieve_approximation_bounds_2.z v = A.map_scalar_mult (F.translation v) y := F.translation_eq
  refine ⟨adelic_structure.mass_le_height_all_rational_points F.construct_matrix_family_sieve_approximation_bounds_2.tomatrix_step_function_data_structure F.construct_matrix_family_sieve_approximation_bounds_2.fin (int_pair_to_rat_pair s), hR ▸ euclidean_step_telescoping_bounds.stepped_point_is_nonzero F.construct_matrix_family_sieve_approximation_bounds_2 hoff,
    ?_, ?_⟩
  · simp [translation_data_structure.extract_z_component, euclidean_step_telescoping_bounds.euclidean_sequence_length_sum F.construct_matrix_family_sieve_approximation_bounds_2 hoff, hz, admissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action]
  · have h := S.height_basic_properties_hold.elliptic_height F.construct_matrix_family_sieve_approximation_bounds_2 s hs.1 hoff
    simp only [hz, d.degree_invariant_under_torsor _ hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hR, F.H_eq_via_subtype] at h
    simp only [translation_data_structure.extract_z_component, translation_data_structure.height_bound_expression_translation_point_helpers]
    push_cast at h ⊢
    linarith

private theorem height_squared_expansion {A : adelic_structure} {σ : Type} [DecidableEq σ] {Z : σ → integer_field_index} {α γ :
    σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : translation_data_structure Z α γ y ρ k N H π')
    (s : ℤ × ℤ) (hs : F.construct_matrix_family_sieve_approximation_bounds_2.twisted_all_steps_in_complement (int_pair_to_rat_pair s)) :
    norm_from_origin (F.extract_z_component s).shift_by_neg_mean ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.construct_matrix_family_sieve_approximation_bounds_2.total_rank_sum), finite_strict_complete_distance.log_cubed_bound (F.construct_matrix_family_sieve_approximation_bounds_2.step_infimum_submodule (e + 1)) -
        (2 * F.construct_matrix_family_sieve_approximation_bounds_2.total_rank_sum + 1) * ∑ v, (F.construct_matrix_family_sieve_approximation_bounds_2.z v).step_mean - F.construct_matrix_family_sieve_approximation_bounds_2.total_rank_sum * (F.construct_matrix_family_sieve_approximation_bounds_2.total_rank_sum + 1) * A.M.top_val -
        (∑ v, (F.construct_matrix_family_sieve_approximation_bounds_2.z v).step_mean) ^ 2 := by
  have hlg := matrix_step_filtration_foundations.matrix_step_function_data_structure.quadratic_sum_formula F.construct_matrix_family_sieve_approximation_bounds_2.tomatrix_step_function_data_structure hs.1
  have h_sieve_weight := matrix_step_filtration_foundations.matrix_step_function_data_structure.euclidean_sequence_length_sum F.construct_matrix_family_sieve_approximation_bounds_2.tomatrix_step_function_data_structure hs.1
  rw [matrix_step_filtration_foundations.matrix_step_function_data_structure.step_identity_on_valid_points F.construct_matrix_family_sieve_approximation_bounds_2.tomatrix_step_function_data_structure hs] at hlg h_sieve_weight
  have hm : top_val (A.M.Sub Unit) = 1 := A.mass
  rw [step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomposition hm, translation_data_structure.extract_z_component, h_sieve_weight]
  linarith

def filtered_height_constant_density_approximation_sieve_2 : Prop :=
  ∀ {A : adelic_structure} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_field_index} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : translation_data_structure Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.valid_params_structure s →
        F.valid_params_structure s' → norm_from_origin (F.extract_z_component s).shift_by_neg_mean = norm_from_origin (F.extract_z_component s').shift_by_neg_mean

theorem filtered_height_constant_density_approximation_sieve_3 : filtered_height_constant_density_approximation_sieve_2 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have h₀ : 0 ≤ norm_from_origin (F.extract_z_component s).shift_by_neg_mean := dist_nonneg
  have h₀' : 0 ≤ norm_from_origin (F.extract_z_component s').shift_by_neg_mean := dist_nonneg
  rw [← pow_left_inj₀ h₀ h₀' two_ne_zero, height_squared_expansion F s (key_property_holds F s hs),
    height_squared_expansion F s' (key_property_holds F s' hs')]

end multivariate_polynomial_homogeneous.density_approximation_sieve

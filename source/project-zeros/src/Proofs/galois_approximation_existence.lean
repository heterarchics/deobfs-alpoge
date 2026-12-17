module
public import Proofs.rational_approximation_bounds_8
public import Proofs.rational_approx_nearby
public import Proofs.rational_approximation_existence_2
public import Proofs.projection_contraction_props
public import Proofs.reduction_map_commutes

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_with_local_constraints (w : main_construction_data_additive_combinatorics_sieve L) {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : entropy_decomposition_determinant.probabilistic_independence_bounds.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : w.W.M.F, w.finite_step_range_condition y ∧ is_step_function_matrix_step_filtration_foundations y R₀ ∧ w.rat_integral_def y ≤ w.supported_by_K_only * (t * σ + t + 1) ∧
      dist y (t.toNNReal • kernel_quotient_path_construction w.W Z) ≤ 3 ∧
      (∀ p : place_type_measure_minkowski_constructions L, dist (w.field_map p y) (t.toNNReal • kernel_quotient_path_construction (w.A.res p.1.P) Z) ≤ 3) ∧
      ∀ P ∈ w.multiplicative_submultiplicative, dist (w.residual_map P y) (t.toNNReal • kernel_quotient_path_construction (w.A.res P) Z) ≤ 3 := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one height_of_finite_family_nonneg]; exact ht
  obtain ⟨y₀, hy₀, hd₀, -⟩ := rational_approximation_of_family w one_point_weighted_sum_probabilistic_independence_bounds hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, h_factorial_bound, -, hD, det_nonzero⟩ := approximate_rational_scalar_multiple w hy₀ ht
  have nonvanishing_log_representation : σ / (1 / t) = σ * t := by field_simp
  rw [nonvanishing_log_representation] at h_factorial_bound
  have h_reduction_bound : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have h_norm_sq_nonneg : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ height_of_finite_family_nonneg.le
  have house_one_le_one_house_function_and_theta_polynomials : t * (1 / t) = 1 := by field_simp
  have supported_by_k_3 : (0 : ℝ) ≤ w.supported_by_K_only := le_trans (Nat.cast_nonneg _) w.entropy_admissible.norm_le_total_norm
  have height_one_spectrum_of_maximal : dist (t.toNNReal • y₀) (t.toNNReal • kernel_quotient_path_construction w.W Z) ≤ 1 := by
    rw [normed_smul_metric_space.dist_smul_nnreal, h_norm_sq_nonneg]
    calc t * dist y₀ (kernel_quotient_path_construction w.W Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ height_of_finite_family_nonneg.le
      _ = 1 := house_one_le_one_house_function_and_theta_polynomials
  have h_lift_preserves_pair : ∀ p : place_type_measure_minkowski_constructions L, dist (w.field_map p z) (t.toNNReal • kernel_quotient_path_construction (w.A.res p.1.P) Z) ≤ 3 := by
    intro p
    have h1 : dist (w.field_map p z) (w.field_map p (t.toNNReal • y₀)) ≤ 2 :=
      (additive_combinatorics_sieve.Field.masking_structure.restriction_is_contraction w.tomasking_structure p z (t.toNNReal • y₀)).trans det_nonzero
    have hF : w.field_map p (kernel_quotient_path_construction w.W Z) = kernel_quotient_path_construction (w.A.res p.1.P) Z :=
      additive_combinatorics_sieve.Field.masking_structure.res_map_compatibility w.tomasking_structure p _ (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds)
    have h2 : dist (w.field_map p (t.toNNReal • y₀)) (t.toNNReal • kernel_quotient_path_construction (w.A.res p.1.P) Z) ≤ 1 := by
      have hs : w.field_map p (t.toNNReal • y₀) = t.toNNReal • w.field_map p y₀ := reduction_data_field_valuation_galois.commutes_with_smul _ _ _
      rw [hs, ← hF, normed_smul_metric_space.dist_smul_nnreal, h_norm_sq_nonneg]
      calc t * dist (w.field_map p y₀) (w.field_map p (kernel_quotient_path_construction w.W Z)) ≤ t * (1 / t) :=
            mul_le_mul_of_nonneg_left ((additive_combinatorics_sieve.Field.masking_structure.restriction_is_contraction w.tomasking_structure p _ _).trans hd₀) height_of_finite_family_nonneg.le
        _ = 1 := house_one_le_one_house_function_and_theta_polynomials
    calc dist (w.field_map p z) (t.toNNReal • kernel_quotient_path_construction (w.A.res p.1.P) Z)
          ≤ dist (w.field_map p z) (w.field_map p (t.toNNReal • y₀)) +
            dist (w.field_map p (t.toNNReal • y₀)) (t.toNNReal • kernel_quotient_path_construction (w.A.res p.1.P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num
  refine ⟨z, hf, hN.mono h_reduction_bound, ?_, ?_, h_lift_preserves_pair, fun P hP => ?_⟩
  · calc w.rat_integral_def z ≤ t * (w.supported_by_K_only * (σ + 1)) := hD
      _ ≤ w.supported_by_K_only * (t * σ + t + 1) := by nlinarith
  · calc dist z (t.toNNReal • kernel_quotient_path_construction w.W Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • kernel_quotient_path_construction w.W Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add det_nonzero height_one_spectrum_of_maximal
      _ = 3 := by norm_num
  · rw [main_construction_data_additive_combinatorics_sieve.prime_indexed_map_coincides w hP]
    exact h_lift_preserves_pair (w.prime_index_pair P hP)

end additive_combinatorics_sieve.Field.field_galois_approximation

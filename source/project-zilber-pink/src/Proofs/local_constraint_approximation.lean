module

public import Proofs.rational_approximation_4
public import Proofs.approximation_within_radius
public import Proofs.rational_scalar_approx

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A}

theorem approximation_with_local_constraints (hA : d.good_curve_structure 2000) {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {σ t : ℝ} (hσ : 1 ≤ σ)
    (hH : entropy_decomposition_determinant.probabilistic_independence_bounds.H Z ≤ σ ^ 2) (ht : 1 ≤ t) {R₀ : ℕ}
    (hR₀ : t * 20 * σ * (1 + Real.log (σ * t)) + 3 ≤ R₀) :
    ∃ y : A.M.F, A.finite_step_range_condition y ∧ is_step_function_matrix_step_filtration_foundations y R₀ ∧ d.D y ≤ 2000 * (t * σ + t + 1) ∧
      dist y (t.toNNReal • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ 3 ∧
      ∀ P : Nat.Primes, dist (A.field_map P y) (t.toNNReal • gamma_condition (A.res P) Z) ≤ 3 := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by linarith
  have hδ : (0 : ℝ) < 1 / t := by positivity
  have hδ₁ : 1 / t ≤ 1 := by rw [div_le_one height_of_finite_family_nonneg]; exact ht
  obtain ⟨y₀, hy₀, hd₀, hP₀⟩ := rational_approximation_of_family (A := A) hA one_point_weighted_sum_probabilistic_independence_bounds hσ hδ hδ₁ hH
  obtain ⟨z, N, hf, hN, h_factorial_bound, -, hD, det_nonzero⟩ := approximate_rational_scalar_multiple hA hy₀ ht
  have nonvanishing_log_representation : σ / (1 / t) = σ * t := by field_simp
  rw [nonvanishing_log_representation] at h_factorial_bound
  have h_reduction_bound : N ≤ R₀ := by
    have : (N : ℝ) ≤ R₀ := by nlinarith
    exact_mod_cast this
  have h_norm_sq_nonneg : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ height_of_finite_family_nonneg.le
  have house_one_le_one_house_function_and_theta_polynomials : t * (1 / t) = 1 := by field_simp
  have height_one_spectrum_of_maximal : dist (t.toNNReal • y₀) (t.toNNReal • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ 1 := by
    rw [normed_smul_metric_space.dist_smul_nnreal, h_norm_sq_nonneg]
    calc t * dist y₀ (gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hd₀ height_of_finite_family_nonneg.le
      _ = 1 := house_one_le_one_house_function_and_theta_polynomials
  refine ⟨z, hf, hN.mono h_reduction_bound, ?_, ?_, fun P => ?_⟩
  · nlinarith
  · calc dist z (t.toNNReal • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z)
          ≤ dist z (t.toNNReal • y₀) + dist (t.toNNReal • y₀) (t.toNNReal • gamma_condition A.toadmissible_structure_entropy_decomposition_determinant Z) :=
            dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add det_nonzero height_one_spectrum_of_maximal
      _ = 3 := by norm_num
  · have h1 : dist (A.field_map P z) (A.field_map P (t.toNNReal • y₀)) ≤ 2 := by
      have := (matroid_structure_entropy_decomposition_determinant_3.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul z (t.toNNReal • y₀)
      simp only [NNReal.coe_one, one_mul] at this
      linarith
    have h2 : dist (A.field_map P (t.toNNReal • y₀)) (t.toNNReal • gamma_condition (A.res P) Z) ≤ 1 := by
      rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal, h_norm_sq_nonneg]
      calc t * dist (A.field_map P y₀) (gamma_condition (A.res P) Z) ≤ t * (1 / t) := mul_le_mul_of_nonneg_left (hP₀ P) height_of_finite_family_nonneg.le
        _ = 1 := house_one_le_one_house_function_and_theta_polynomials
    calc dist (A.field_map P z) (t.toNNReal • gamma_condition (A.res P) Z)
          ≤ dist (A.field_map P z) (A.field_map P (t.toNNReal • y₀)) +
            dist (A.field_map P (t.toNNReal • y₀)) (t.toNNReal • gamma_condition (A.res P) Z) := dist_triangle _ _ _
      _ ≤ 2 + 1 := add_le_add h1 h2
      _ = 3 := by norm_num

end additive_combinatorics_sieve

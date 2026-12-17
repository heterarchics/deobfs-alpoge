module

public import Proofs.sieve_equidistribution_estimate
public import Proofs.rational_approximation_bound
public import Proofs.sl2_approximation
public import Proofs.projective_distance_sieve
public import Proofs.matrix_null_vector_bounds
public import Proofs.zeta_frobenius_convergence
public import Proofs.step_projection_volume
public import Proofs.frobenius_twist_construction
public import Proofs.coprime_matrix_submodule
public import Proofs.lift_construction_height_bound
public import Proofs.projection_norm_lipschitz
public import Proofs.admissible_density_projection
public import Proofs.projection_orth_decomp
public import Proofs.riemann_sum_norm_bounds
public import Proofs.step_function_lattice_metric
public import Proofs.step_function_convolution_2
public import Proofs.joint_measure_shifts
public import Proofs.sup_convolution_approximation
public import Proofs.step_function_operations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.truncation_scaling_distortion_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem truncation_idempotent_on_truncated {A : matroid_structure_entropy_decomposition_determinant_3} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) : (t • u).is_rat_trunc (R : ℝ≥0) = t • u := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ height_of_finite_family_nonneg, neg_mul, div_mul_cancel₀ _ height_of_finite_family_nonneg.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) height_of_finite_family_nonneg

theorem truncation_distance_bound_truncation_scaling_distortion_bounds {A : matroid_structure_entropy_decomposition_determinant_3} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) (hud : dist u x ≤ o) : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [truncation_idempotent_on_truncated ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle ((t • x).is_rat_trunc (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (t • u) (t • x)]

theorem scaled_element_close {A : matroid_structure_entropy_decomposition_determinant_3} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) (hud : dist u x ≤ o) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : top_val (A.M.Sub Unit) = 1 := submodule_index_one A
  have inverse_complexity_factor : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • x).is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 := truncation_distance_bound_truncation_scaling_distortion_bounds ht hu hud
  have h3 := dist_triangle (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ((t • x).is_rat_trunc (R : ℝ≥0)) (t • x)
  linarith [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ((t • x).is_rat_trunc (R : ℝ≥0))]

theorem exists_approximate_scaled_point (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {x u : w.A.M.F} (hx0 : x.step_mean = 0) {t : ℝ≥0} (ht : 0 < t)
    {R : ℕ} {o e G D : ℝ} (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) (hud : dist u x ≤ o) (ha : w.approximation_sequence x G D e) :
    ∃ index_map_apply : w.A.M.F, w.A.finite_step_range_condition index_map_apply ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations index_map_apply (2 * R + 2) ∧ w.d.D index_map_apply ≤ t * D ∧
      dist index_map_apply (t • x) ≤ 2 + 2 * (t * e) + 4 * (t * o) := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  obtain ⟨a, h_ceil_bound_11, hae⟩ := ha
  have hypotheses_imply_all_satisfying := IsRat.smul w.f_prime_additive h_ceil_bound_11 t
  have hc := IsRat.is_rat_trunc w.f_prime_additive hypotheses_imply_all_satisfying (R : ℝ≥0)
  set y := (t • a).is_rat_trunc (R : ℝ≥0) with hy
  have h_step_mean_eq_sum : |y.step_mean| ≤ R := by
    have h1 := step_function_structure_entropy_decomposition_determinant.abs_value_bound_by_norm hm y
    have h2 := step_function_structure_entropy_decomposition_determinant.bounded_support_step.ball_bounds (step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps (t • a) (R : ℝ≥0)) (by positivity) hm.le
    simp only [NNReal.coe_natCast] at h2
    linarith
  have hc' : IsRat w.d y.is_rat_of (2 * R) (t * D) := hc.mono (by simp only [NNReal.coe_natCast]; linarith)
    (by simp)
  obtain ⟨index_map_apply, index_map_property, h_index_map_prop, h_witness_54, h_index_bound, -⟩ :=
    IsRat.quantize_step w.f_prime_additive hc' (δ := 1) (R' := ((2 * R + 2 : ℕ) : ℝ)) one_pos (by push_cast; linarith)
  have hint : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations index_map_apply (2 * R + 2) := by
    obtain ⟨hs, hr⟩ := h_index_map_prop
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 (((2 * R + 2 : ℕ) : ℝ) + 1) (by linarith)
  refine ⟨index_map_apply, index_map_property, hint, h_witness_54, ?_⟩
  have hyx : dist y (t • x) ≤ t * e + 2 * (t * o) := by
    have h1 : dist y ((t • x).is_rat_trunc (R : ℝ≥0)) ≤ dist (t • a) (t • x) :=
      by simpa using (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • a) (t • x)
    have h2 : dist (t • a) (t • x) ≤ t * e := by
      rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
      exact mul_le_mul_of_nonneg_left hae t.2
    have h3 := truncation_distance_bound_truncation_scaling_distortion_bounds ht hu hud
    linarith [dist_triangle y ((t • x).is_rat_trunc (R : ℝ≥0)) (t • x)]
  have h_step_mean_zero_17 : (t • x).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hx0, mul_zero]
  have hyc : dist y y.is_rat_of ≤ |y.step_mean| := by
    have h1 := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm y y.is_rat_of
    rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent hm, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm, dist_self, sub_zero] at h1
    have h2 : dist y y.is_rat_of ^ 2 ≤ |y.step_mean| ^ 2 := by rw [h1, sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 h2
  have integrality_result : |y.step_mean| ≤ dist y (t • x) := by
    have := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm y (t • x)
    rwa [h_step_mean_zero_17, sub_zero] at this
  have := dist_triangle index_map_apply y.is_rat_of (t • x)
  have := dist_triangle y.is_rat_of y (t • x)
  linarith [dist_comm y y.is_rat_of]

end spectral_character_approximation.truncation_scaling_distortion_bounds

module
public import Proofs.difference_operator_bounds
public import Proofs.cone_volume_truncation
public import Proofs.cone_decomposition_validity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.galois_compositum_lift
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.truncation_cone_approximation

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem cone_approximation_error_bound_polynomial_approximation_core (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r)
    (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : bounded_support_function p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1)
    (h_degree_bound_13 : ∀ k ≤ r, approx_pair_shift_probabilistic_independence_bounds_2 δ (additive_combinatorics_sieve.Cone.cone_module_from_family S n (index_shift_operator r k (shifted_threshold_coefficient r (r - k) k f))) (weighted_average_moment_function S n ϖ r 0 f))
    (h0 : ∀ E : product_finite_type → Fin (r + 1) → ZMod (p ^ n), uniform_random_variable E → norm_from_origin (proj_onto_set (weighted_average_moment_function S n ϖ r 0 f E)) ≤ δ)
    {E : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    dist (weighted_average_moment_function S n ϖ r 0 f E) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f) E) ≤
      100 * (r + 1) * (δ + √(δ * (r * norm_from_origin (kernel_quotient_path_construction W E) + r * √((r + 1) * n * Real.log p) + r + 1))) := by
  have hsq := spectral_character_approximation.normalization_structure.cone_approximation_error_bound_sieve_approximation S hW hp hr hpr hn hϖ hf hδ h_degree_bound_13 h0 hE
  have hhk : norm_from_origin (weighted_average_moment_function S n ϖ r 0 f E) ≤ norm_from_origin (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f) E) +
      dist (weighted_average_moment_function S n ϖ r 0 f E) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f) E) := by
    show dist (weighted_average_moment_function S n ϖ r 0 f E) 0 ≤ dist (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f) E) 0 +
      dist (weighted_average_moment_function S n ϖ r 0 f E) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f) E)
    linarith [dist_triangle (weighted_average_moment_function S n ϖ r 0 f E) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f) E) 0]
  have place_log_norm_bound : norm_from_origin (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f) E) ≤ 6 * r * √((r + 1) * n * Real.log p) := by
    have h := additive_combinatorics_sieve.Cone.cone_norm_bound S (A := taylor_coefficient_matrix r f) (fun α => spectral_character_approximation.truncation_cone_approximation.base_truncation_has_property hf α)
      (ϱ := 6 * (r : ℝ≥0)) ?_ hE
    · simp only [Fintype.card_fin] at h
      push_cast at h
      exact h
    · intro α μ _
      simp only [taylor_coefficient_matrix]
      split_ifs
      · have reduction_coordinate_height_dichotomy : 5 * r + (r - ((α : ℕ) + 0)) - ((α : ℕ) + 0 + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast reduction_coordinate_height_dichotomy
      · positivity
  set d := dist (weighted_average_moment_function S n ϖ r 0 f E) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f) E) with hd
  set M := norm_from_origin (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f) E) with hM
  set expressible_with_equality_constraint := norm_from_origin (kernel_quotient_path_construction W E) with hFn
  set R := √((r + 1) * n * Real.log p) with hR
  set G := (r : ℝ) * expressible_with_equality_constraint + r * R + r + 1 with hG
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_cone_nonneg : 0 ≤ expressible_with_equality_constraint := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _
  have r_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have moller_character_formula : 0 ≤ d := dist_nonneg
  have h_min_spec : 0 ≤ G := by positivity
  have ha0 : 0 ≤ 10 * ((r : ℝ) + 1) * δ := by positivity
  set a := 10 * ((r : ℝ) + 1) * δ with ha
  set b := a * (10 * r * expressible_with_equality_constraint + 2 * M + (r + 1) * δ) with hb
  have h1 : d ^ 2 ≤ a * d + b := by
    have := mul_le_mul_of_nonneg_left hhk ha0
    nlinarith
  have hs : 10 * r * expressible_with_equality_constraint + 2 * M + (r + 1) * δ ≤ 12 * G := by
    have : ((r : ℝ) + 1) * δ ≤ (r : ℝ) + 1 := by nlinarith
    have : 10 * (r : ℝ) * expressible_with_equality_constraint ≤ 12 * (r * expressible_with_equality_constraint) := by nlinarith [mul_nonneg hr0 h_cone_nonneg]
    nlinarith [mul_nonneg hr0 r_nonneg]
  have corollary_Q : 0 ≤ b := by
    have : 0 ≤ M := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _
    positivity
  have hq : d ≤ a + √b := by
    by_contra hc
    push_neg at hc
    have quadratic_form_bound_by_rank := Real.sqrt_nonneg b
    have h_norm_sq_bound_9 := Real.sq_sqrt corollary_Q
    nlinarith [mul_pos (lt_of_le_of_lt (add_nonneg ha0 quadratic_form_bound_by_rank) hc) (sub_pos.2 hc),
      mul_nonneg quadratic_form_bound_by_rank (sub_nonneg.2 (le_trans (le_add_of_nonneg_left ha0) hc.le))]
  have hb' : b ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := by
    have e1 : b ≤ a * (12 * G) := mul_le_mul_of_nonneg_left hs ha0
    have e2 : 0 ≤ δ * G := mul_nonneg hδ h_min_spec
    have eval_rename_sum_inr_eq_aeval_map : 120 * ((r : ℝ) + 1) ≤ (100 * ((r : ℝ) + 1)) ^ 2 := by nlinarith
    calc b ≤ a * (12 * G) := e1
      _ = 120 * ((r : ℝ) + 1) * (δ * G) := by rw [ha]; ring
      _ ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := mul_le_mul_of_nonneg_right eval_rename_sum_inr_eq_aeval_map e2
  have quadratic_form_bound_by_rank : √b ≤ 100 * ((r : ℝ) + 1) * √(δ * G) := by
    calc √b ≤ √((100 * ((r : ℝ) + 1)) ^ 2 * (δ * G)) := Real.sqrt_le_sqrt hb'
      _ = 100 * ((r : ℝ) + 1) * √(δ * G) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have h_idempotent_9 : a ≤ 100 * ((r : ℝ) + 1) * δ := by rw [ha]; nlinarith
  calc d ≤ a + √b := hq
    _ ≤ 100 * ((r : ℝ) + 1) * δ + 100 * ((r : ℝ) + 1) * √(δ * G) := add_le_add h_idempotent_9 quadratic_form_bound_by_rank
    _ = 100 * (r + 1) * (δ + √(δ * (r * expressible_with_equality_constraint + r * R + r + 1))) := by rw [hG]; ring

end spectral_character_approximation.normalization_structure.galois_compositum_lift

module
public import Proofs.field_sieve_construction
public import Proofs.covering_contraction_bounds
public import Proofs.projection_module_properties
public import Proofs.rational_approx_sum
public import Proofs.reduction_distance_approx_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

private theorem ratio_bound_one_tenth {t c H K Λ : ℝ} (ht : 10 ^ 4 ≤ t) (hc : c ≤ 10 ^ 16) (hH : H ≤ c * t ^ 5)
    (hK : 1 ≤ K * t ^ 4) (hΛ : t ^ 20 ≤ Λ) : H / (K * Λ) ≤ 1 / 10 := by
  have height_of_finite_family_nonneg : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hK0 : 0 < K := by
    by_contra hk
    push_neg at hk
    have : K * t ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (pow_nonneg height_of_finite_family_nonneg.le 4)
    linarith
  have pow_k_eq_16 : t ^ 16 ≤ K * Λ := by
    calc t ^ 16 = 1 * t ^ 16 := by ring
      _ ≤ (K * t ^ 4) * t ^ 16 := mul_le_mul_of_nonneg_right hK (pow_nonneg height_of_finite_family_nonneg.le 16)
      _ = K * t ^ 20 := by ring
      _ ≤ K * Λ := mul_le_mul_of_nonneg_left hΛ hK0.le
  have hd_one_one : (10 : ℝ) ^ 17 ≤ t ^ 11 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 11)
  have h_applied_10 : c * t ^ 5 ≤ 10 ^ 16 * t ^ 5 := mul_le_mul_of_nonneg_right hc (pow_nonneg height_of_finite_family_nonneg.le 5)
  have h_compact : 0 < K * Λ := lt_of_lt_of_le (pow_pos height_of_finite_family_nonneg 16) pow_k_eq_16
  rw [div_le_iff₀ h_compact]
  have : 10 ^ 16 * t ^ 5 * 10 ≤ t ^ 16 := by
    calc 10 ^ 16 * t ^ 5 * 10 = 10 ^ 17 * t ^ 5 := by ring
      _ ≤ t ^ 11 * t ^ 5 := mul_le_mul_of_nonneg_right hd_one_one (pow_nonneg height_of_finite_family_nonneg.le 5)
      _ = t ^ 16 := by ring
  nlinarith

theorem main_construction_data_additive_combinatorics_sieve.dist_reduction_approx_bound (P : Nat.Primes) {x f y z : w.W.M.F} {a b c : ℝ} (hy : dist y x ≤ a)
    (hz : dist z f ≤ b) (hd : dist (w.truncated_composition_in_kernel P (y ⊞₂ z)) (w.truncated_composition_in_kernel P y ⊞₂ w.truncated_composition_in_kernel P z) ≤ c) :
    dist (w.truncated_composition_in_kernel P (x ⊞₂ f)) (w.truncated_composition_in_kernel P x ⊞₂ w.truncated_composition_in_kernel P f) ≤ 2 * (a + b) + c := by
  have h1 : dist (w.truncated_composition_in_kernel P (x ⊞₂ f)) (w.truncated_composition_in_kernel P (y ⊞₂ z)) ≤ a + b := by
    refine le_trans (w.dist_bound_via_local_conditions P _ _) (le_trans (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _) ?_)
    rw [dist_comm x, dist_comm f]
    exact add_le_add hy hz
  have h3 : dist (w.truncated_composition_in_kernel P y ⊞₂ w.truncated_composition_in_kernel P z) (w.truncated_composition_in_kernel P x ⊞₂ w.truncated_composition_in_kernel P f) ≤ a + b :=
    le_trans (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)
      (add_le_add (le_trans (w.dist_bound_via_local_conditions P _ _) hy) (le_trans (w.dist_bound_via_local_conditions P _ _) hz))
  calc dist (w.truncated_composition_in_kernel P (x ⊞₂ f)) (w.truncated_composition_in_kernel P x ⊞₂ w.truncated_composition_in_kernel P f)
      ≤ dist (w.truncated_composition_in_kernel P (x ⊞₂ f)) (w.truncated_composition_in_kernel P (y ⊞₂ z)) +
          dist (w.truncated_composition_in_kernel P (y ⊞₂ z)) (w.truncated_composition_in_kernel P y ⊞₂ w.truncated_composition_in_kernel P z) +
          dist (w.truncated_composition_in_kernel P y ⊞₂ w.truncated_composition_in_kernel P z) (w.truncated_composition_in_kernel P x ⊞₂ w.truncated_composition_in_kernel P f) := dist_triangle4 _ _ _ _
    _ ≤ (a + b) + c + (a + b) := by gcongr
    _ = 2 * (a + b) + c := by ring

theorem main_construction_data_additive_combinatorics_sieve.approx_homomorphism_lipschitz_transfer (sc : additive_combinatorics_sieve.sieve_parameter_context) (hω : w.monotone_predicate_le sc.ω) (hc : w.supported_by_K_only ≤ sc.T) {x x' f : w.W.M.F}
    {elementary_transform_set class_preserves_equivalence h_complexity_nn : ℝ} (hx : w.approximation_sequence x sc.G sc.G sc.e) (hx' : w.approximation_sequence x' sc.G sc.G sc.e) (rational_in_zmultiples_implies_zero : f.step_mean = 0)
    (hf : w.approximation_sequence f elementary_transform_set class_preserves_equivalence sc.e) (closeness_mono : 1 ≤ elementary_transform_set) (h_mem_span_4 : elementary_transform_set ≤ 10 * (sc.G / sc.e)) (h_class_nonneg : 0 ≤ class_preserves_equivalence)
    (hBf : class_preserves_equivalence ≤ 3000 * w.supported_by_K_only * sc.G)
    (h : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.truncated_composition_in_kernel P x ⊞₂ w.truncated_composition_in_kernel P f) (w.truncated_composition_in_kernel P x' ⊞₂ w.truncated_composition_in_kernel P f) ≤ h_complexity_nn) :
    dist (x ⊞₂ f) (x' ⊞₂ f) ≤ h_complexity_nn + 20 * sc.e := by
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have h_ramification_tower : sc.e ≤ 1 / sc.T := sc.degree_bound_under_map_over_morphism
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans h_ramification_tower (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT h_ideal_gen_prop
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.scale_bound
  obtain ⟨t, h_t_def_2⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← h_t_def_2] at hΛ
  have h_mono_projection : elementary_transform_set ≤ 10 * t := by rw [h_t_def_2]; exact h_mem_span_4
  have g_le_t : t * sc.e = sc.G := by rw [h_t_def_2, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [h_t_def_2, le_div_iff₀ he]; nlinarith
  have h_aeval_ne_zero : sc.G ≤ t := by rw [h_t_def_2, le_div_iff₀ he]; nlinarith
  have main_hypothesis_bundle_instance : 1 ≤ t * sc.e := by rw [g_le_t]; linarith
  have height_of_finite_family_nonneg : 0 < t := lt_of_lt_of_le (by norm_num) ht
  obtain ⟨D, h_disc_eq⟩ : ∃ D : ℝ, D = (Fintype.card w.D : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [h_disc_eq]; positivity
  have hdc_2 : D ≤ w.supported_by_K_only := by rw [h_disc_eq]; exact w.card_D_le_bound
  have hc0 : 0 ≤ w.supported_by_K_only := le_trans hD0 hdc_2
  have hct : w.supported_by_K_only ≤ t := by linarith
  have h_diff_det : D ≤ t := le_trans hdc_2 hct
  have max_coefficient_norm : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg height_of_finite_family_nonneg.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have galois_descent_main_group_action_analytic_chart_data : t ≤ t ^ 4 := by
    have h1 : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ (by linarith)
    calc t = t * 1 := by ring
      _ ≤ t * t ^ 3 := mul_le_mul_of_nonneg_left h1 height_of_finite_family_nonneg.le
      _ = t ^ 4 := by ring
  have h_square_lower_bound : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_aeval_transfer : class_preserves_equivalence ≤ 3000 * t ^ 2 := by
    have : w.supported_by_K_only * sc.G ≤ t * t := mul_le_mul hct h_aeval_ne_zero (by linarith) height_of_finite_family_nonneg.le
    nlinarith only [this, hBf]
  obtain ⟨δ, h_delta_def⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_delta_def]; positivity
  have hδ1 : δ ≤ 1 := by rw [h_delta_def]; linarith
  have hS1 : sc.G + 2 * δ ≤ 11 * t := by rw [h_delta_def]; linarith
  have h_kernel_nonzero_3 : elementary_transform_set + 2 * δ ≤ 11 * t := by rw [h_delta_def]; linarith [h_mono_projection]
  obtain ⟨y₁, z₁, hy₁, hz₁, -, -, -, hm₁⟩ := w.sum_approximation_with_local_control hx hf hδ hS1 h_kernel_nonzero_3
  obtain ⟨y₂, z₂, hy₂, hz₂, -, -, -, hm₂⟩ := w.sum_approximation_with_local_control hx' hf hδ hS1 h_kernel_nonzero_3
  obtain ⟨K₁, h_k_def_4⟩ : ∃ K, K = δ ^ 2 / (8 * (11 * t)) := ⟨_, rfl⟩
  have hK₁ : 0 < K₁ := by rw [h_k_def_4]; exact div_pos (pow_pos hδ 2) (by linarith)
  have h_coeff_eq_8 : 8 * (11 * t) * K₁ = δ ^ 2 := by rw [h_k_def_4]; field_simp
  have hq : 2 * (11 * t) / δ ≤ 2200 * t ^ 2 := by
    rw [div_le_iff₀ hδ, h_delta_def]; nlinarith
  have h_h1_nonneg : 0 ≤ sc.G + class_preserves_equivalence + w.supported_by_K_only * (11 * t) * (2 * (11 * t) / δ) := by
    have : 0 ≤ w.supported_by_K_only * (11 * t) * (2 * (11 * t) / δ) := by positivity
    linarith
  have hH₁ : D * (sc.G + class_preserves_equivalence + w.supported_by_K_only * (11 * t) * (2 * (11 * t) / δ)) ≤ 10 ^ 5 * t ^ 5 := by
    have h1 : w.supported_by_K_only * (11 * t) * (2 * (11 * t) / δ) ≤ t * (11 * t) * (2200 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hct (by linarith)) hq (by positivity) (by positivity)
    have h2 : sc.G + class_preserves_equivalence + w.supported_by_K_only * (11 * t) * (2 * (11 * t) / δ) ≤ 10 ^ 5 * t ^ 4 := by
      nlinarith only [h1, h_aeval_ne_zero, galois_descent_main_group_action_analytic_chart_data, h_aeval_transfer, h_square_lower_bound, height_of_finite_family_nonneg]
    calc D * (sc.G + class_preserves_equivalence + w.supported_by_K_only * (11 * t) * (2 * (11 * t) / δ)) ≤ t * (10 ^ 5 * t ^ 4) :=
          mul_le_mul h_diff_det h2 h_h1_nonneg height_of_finite_family_nonneg.le
      _ = 10 ^ 5 * t ^ 5 := by ring
  have one_le_k1_t_pow4 : 1 ≤ K₁ * t ^ 4 := by
    have : K₁ * t ^ 4 = sc.G ^ 2 * t / 880000 := by
      rw [h_k_def_4, h_delta_def, ← g_le_t]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    have g2_bound : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
      norm_num at this ⊢; linarith
    linarith only [mul_le_mul g2_bound ht (by norm_num) (by positivity)]
  have hs₁ := ratio_bound_one_tenth ht (by norm_num) hH₁ one_le_k1_t_pow4 hΛ
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2 + D * (sc.G + class_preserves_equivalence + w.supported_by_K_only * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ) +
      D * (sc.G + class_preserves_equivalence + w.supported_by_K_only * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ)) fun P =>
        dist (w.truncated_composition_in_kernel P (x ⊞₂ f)) (w.truncated_composition_in_kernel P (x' ⊞₂ f)) ≤ h_complexity_nn + 8 * sc.e + 18 * δ := by
    have m₁ := hm₁ sc.ω hω K₁ hK₁
    have m₂ := hm₂ sc.ω hω K₁ hK₁
    rw [← h_disc_eq] at m₁ m₂
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod sc.ω h m₁) m₂)
      (le_of_eq (by ring)) ?_
    rintro P - ⟨⟨hP, hP₁, -⟩, hP₂, -⟩
    rw [h_coeff_eq_8] at hP₁ hP₂
    have d₁ := w.dist_reduction_approx_bound P hy₁ hz₁ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₁; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    have d₂ := w.dist_reduction_approx_bound P hy₂ hz₂ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₂; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    calc dist (w.truncated_composition_in_kernel P (x ⊞₂ f)) (w.truncated_composition_in_kernel P (x' ⊞₂ f))
        ≤ dist (w.truncated_composition_in_kernel P (x ⊞₂ f)) (w.truncated_composition_in_kernel P x ⊞₂ w.truncated_composition_in_kernel P f) +
            dist (w.truncated_composition_in_kernel P x ⊞₂ w.truncated_composition_in_kernel P f) (w.truncated_composition_in_kernel P x' ⊞₂ w.truncated_composition_in_kernel P f) +
            dist (w.truncated_composition_in_kernel P x' ⊞₂ w.truncated_composition_in_kernel P f) (w.truncated_composition_in_kernel P (x' ⊞₂ f)) := dist_triangle4 _ _ _ _
      _ ≤ (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) + h_complexity_nn +
            (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) := by
          rw [dist_comm (w.truncated_composition_in_kernel P x' ⊞₂ w.truncated_composition_in_kernel P f)]
          exact add_le_add (add_le_add d₁ hP) d₂
      _ = h_complexity_nn + 8 * sc.e + 18 * δ := by ring
  obtain ⟨yx, h_yx_exists, hyx⟩ := id hx
  obtain ⟨yx', h_first_3, hyx'⟩ := id hx'
  have wronskian_valuation_bounds : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨u, hu, hud, -⟩ := rational_approximation_pair w h_yx_exists rational_in_zmultiples_implies_zero hf hδ hδ1 wronskian_valuation_bounds closeness_mono rfl rfl
  obtain ⟨u', hu', h_exists_u, -⟩ := rational_approximation_pair w h_first_3 rational_in_zmultiples_implies_zero hf hδ hδ1 wronskian_valuation_bounds closeness_mono rfl rfl
  have hA : w.approximation_sequence (x ⊞₂ f) (2 * (sc.G + elementary_transform_set + 4))
      (sc.G + class_preserves_equivalence + w.supported_by_K_only * (sc.G + elementary_transform_set + 4) * Real.log (2 * (sc.G + elementary_transform_set + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u, hu, ?_⟩
    calc dist u (x ⊞₂ f) ≤ dist u (yx ⊞₂ f) + dist (yx ⊞₂ f) (x ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx x + dist f f) := add_le_add hud (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hA' : w.approximation_sequence (x' ⊞₂ f) (2 * (sc.G + elementary_transform_set + 4))
      (sc.G + class_preserves_equivalence + w.supported_by_K_only * (sc.G + elementary_transform_set + 4) * Real.log (2 * (sc.G + elementary_transform_set + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u', hu', ?_⟩
    calc dist u' (x' ⊞₂ f) ≤ dist u' (yx' ⊞₂ f) + dist (yx' ⊞₂ f) (x' ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx' x' + dist f f) := add_le_add h_exists_u (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hS₂ : sc.G + elementary_transform_set + 4 ≤ 12 * t := by linarith [h_mono_projection]
  have h_norm_sq_nonneg : t * 1 ≤ t * (t * sc.e) := mul_le_mul_of_nonneg_left main_hypothesis_bundle_instance height_of_finite_family_nonneg.le
  have h_log_nonneg_29 : 0 ≤ Real.log (2 * (sc.G + elementary_transform_set + 4) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ, h_delta_def]; linarith)
  have nonvanishing_log_representation : Real.log (2 * (sc.G + elementary_transform_set + 4) / δ) ≤ 2400 * t ^ 2 :=
    le_trans (Real.log_le_sub_one_of_pos (div_pos (by linarith) hδ))
      (by rw [sub_le_iff_le_add, div_le_iff₀ hδ, h_delta_def]; nlinarith only [h_norm_sq_nonneg, hS₂, height_of_finite_family_nonneg, he])
  have h_second_component_17 : sc.G + class_preserves_equivalence + w.supported_by_K_only * (sc.G + elementary_transform_set + 4) * Real.log (2 * (sc.G + elementary_transform_set + 4) / δ) ≤ 10 ^ 5 * t ^ 4 := by
    have h1 : w.supported_by_K_only * (sc.G + elementary_transform_set + 4) * Real.log (2 * (sc.G + elementary_transform_set + 4) / δ) ≤ t * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul (mul_le_mul hct hS₂ (by linarith) height_of_finite_family_nonneg.le) nonvanishing_log_representation h_log_nonneg_29 (by positivity)
    nlinarith only [h1, h_aeval_ne_zero, galois_descent_main_group_action_analytic_chart_data, h_aeval_transfer, h_square_lower_bound, height_of_finite_family_nonneg]
  have h_product_condition : 2 * (sc.G + elementary_transform_set + 4) + 2 * δ ≤ 25 * t := by rw [h_delta_def]; linarith
  obtain ⟨K₃, h_k_def_3⟩ : ∃ K, K = δ ^ 2 / (8 * (25 * t)) := ⟨_, rfl⟩
  have hK₃ : 0 < K₃ := by rw [h_k_def_3]; exact div_pos (pow_pos hδ 2) (by linarith)
  have eight_t_k_three_eq : 8 * (25 * t) * K₃ = δ ^ 2 := by rw [h_k_def_3]; field_simp
  have hq3_2 : 2 * (25 * t) / δ ≤ 5000 * t ^ 2 := by
    rw [div_le_iff₀ hδ, h_delta_def]; linarith only [h_norm_sq_nonneg]
  have h_three_nonneg : 0 ≤ (sc.G + class_preserves_equivalence + w.supported_by_K_only * (sc.G + elementary_transform_set + 4) * Real.log (2 * (sc.G + elementary_transform_set + 4) / δ)) +
      (sc.G + class_preserves_equivalence + w.supported_by_K_only * (sc.G + elementary_transform_set + 4) * Real.log (2 * (sc.G + elementary_transform_set + 4) / δ)) +
      w.supported_by_K_only * (25 * t) * (2 * (25 * t) / δ) := by
    have h1 : 0 ≤ w.supported_by_K_only * (sc.G + elementary_transform_set + 4) * Real.log (2 * (sc.G + elementary_transform_set + 4) / δ) :=
      mul_nonneg (mul_nonneg hc0 (by linarith)) h_log_nonneg_29
    have h2 : 0 ≤ w.supported_by_K_only * (25 * t) * (2 * (25 * t) / δ) := by positivity
    linarith
  have h_def_4 : D * ((sc.G + class_preserves_equivalence + w.supported_by_K_only * (sc.G + elementary_transform_set + 4) * Real.log (2 * (sc.G + elementary_transform_set + 4) / δ)) +
      (sc.G + class_preserves_equivalence + w.supported_by_K_only * (sc.G + elementary_transform_set + 4) * Real.log (2 * (sc.G + elementary_transform_set + 4) / δ)) +
      w.supported_by_K_only * (25 * t) * (2 * (25 * t) / δ)) ≤ 10 ^ 6 * t ^ 5 := by
    have h1 : w.supported_by_K_only * (25 * t) * (2 * (25 * t) / δ) ≤ t * (25 * t) * (5000 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hct (by linarith)) hq3_2 (by positivity) (by positivity)
    have h2 : (sc.G + class_preserves_equivalence + w.supported_by_K_only * (sc.G + elementary_transform_set + 4) * Real.log (2 * (sc.G + elementary_transform_set + 4) / δ)) +
        (sc.G + class_preserves_equivalence + w.supported_by_K_only * (sc.G + elementary_transform_set + 4) * Real.log (2 * (sc.G + elementary_transform_set + 4) / δ)) +
        w.supported_by_K_only * (25 * t) * (2 * (25 * t) / δ) ≤ 10 ^ 6 * t ^ 4 := by
      nlinarith only [h1, h_second_component_17, height_of_finite_family_nonneg]
    calc _ ≤ t * (10 ^ 6 * t ^ 4) := mul_le_mul h_diff_det h2 h_three_nonneg height_of_finite_family_nonneg.le
      _ = 10 ^ 6 * t ^ 5 := by ring
  have term_vzvylp : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
    norm_num at this ⊢; linarith
  have h_one_le_k3_t_pow4 : 1 ≤ K₃ * t ^ 4 := by
    have : K₃ * t ^ 4 = sc.G ^ 2 * t / 2000000 := by
      rw [h_k_def_3, h_delta_def, ← g_le_t]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul term_vzvylp ht (by norm_num) (by positivity)]
  have hs₃ := ratio_bound_one_tenth ht (by norm_num) h_def_4 h_one_le_k3_t_pow4 hΛ
  have key := w.dist_bound_via_covering hA hA' hδ h_product_condition h_product_condition hK₃ sc.ω hω h_ae_nonsingular
    (by rw [← h_disc_eq]; linarith)
  rw [eight_t_k_three_eq, Real.sqrt_sq hδ.le] at key
  rw [h_delta_def] at key
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation

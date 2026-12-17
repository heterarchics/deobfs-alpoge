module

public import Proofs.zeta_approximation_sieve
public import Proofs.rational_approximation_bound
public import Proofs.rational_approx_sum
public import Proofs.error_bound_adjustment

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem addition_of_bounded_elements (ω : prime_weight_structure) {x y : w.A.M.F} {R R' B B' e e' S : ℝ} (hS : 100 ≤ S) (hR : R ≤ S)
    (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) (hx : w.approximation_sequence x R B e)
    (hy : w.approximation_sequence y R' B' e') :
    w.approximation_sequence (x ⊞₂ y) (R + R' + 1 / S) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) (e + e' + 1 / S) := by
  obtain ⟨u, hu, hdu⟩ := hx
  obtain ⟨v, boolean_component_weight, h_forall_k_j⟩ := hy
  have hS0 : 0 < S := by linarith
  obtain ⟨z, hz, det_nonzero, -⟩ := rational_approximation_sum_existence w.f_prime_additive ω hS le_rfl (by rw [div_le_one hS0]; linarith)
    hR hR' hB hB' hΛ hu boolean_component_weight
  refine ⟨z, hz, ?_⟩
  calc dist z (x ⊞₂ y) ≤ dist z (u ⊞₂ v) + dist (u ⊞₂ v) (x ⊞₂ y) := dist_triangle _ _ _
    _ ≤ 1 / S + (dist u x + dist v y) := add_le_add det_nonzero (op_lipschitz _ _ _ _)
    _ ≤ e + e' + 1 / S := by linarith

private theorem inverse_bound_for_large_T {T : ℝ} (hT : 100 ≤ T) : sqrt_three_tau_power_plus_tau_h (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have valuation_subring_integral : 0 < T := by linarith
  unfold sqrt_three_tau_power_plus_tau_h
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul valuation_subring_integral.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have eval_rename_sum_inr_eq_aeval_map : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have bounded_rational_projection_from_linear_map : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

theorem distance_bound_sparse_sums {sc : sieve_parameter_context} (he : sc.e ≤ (sc.T ^ 2)⁻¹) {restricted_subring_mem mv_poly_def : ℕ} [NeZero restricted_subring_mem] [NeZero mv_poly_def]
    {a c : ℕ → ℝ → ℝ≥0} (extended_configuration_data : w.field_sieve_data sc restricted_subring_mem a) (shifted_vector_descent_approximation_framework : w.field_sieve_data sc mv_poly_def c) {B : product_finite_type → ZMod restricted_subring_mem} {V : product_finite_type → ZMod mv_poly_def}
    (hB : uniform_random_variable B) (hV : uniform_random_variable V) :
    sc.ω.weight_exception_sum_bound (3 / sc.T) fun P =>
      ∀ E F : product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E → uniform_random_variable F →
        probability_x (fun o => E o ≠ slice_by_fixed_q _ (lift_vec_to_O B) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        probability_x (fun o => F o ≠ slice_by_fixed_q _ (lift_vec_to_O V) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        dist (w.A.field_map P (extended_configuration_data.Y B ⊞₂ shifted_vector_descent_approximation_framework.Y V)) (w.parallel_set P sc.n a E ⊞₂ w.parallel_set P sc.n c F) ≤ 5 / sc.T := by
  classical
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have he0 := sc.chain_edge_lengths_positive
  have hG : sc.T ≤ sc.G := sc.t_upper_bound
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have inv_pos_bound : 0 < sc.T⁻¹ := by positivity
  have he1 : sc.e ≤ sc.T⁻¹ / 100 := by
    have : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
    rw [this] at he
    nlinarith
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ valuation_subring_integral]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ valuation_subring_integral.ne'
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.tau_le_bound_2]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one inv_pos_bound.le (by linarith) (by norm_num)
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have h_diag : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.scaled_component_has P hP).2 _
  have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
    intro Q _ hQ P hP
    have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [div_le_iff₀ h_log_height_nonneg_2]
    have := h_diag P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.scaled_component_has P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.log_bound_34
  obtain ⟨bounded_path_result, h_approximation_7⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.shift_error_bound w extended_configuration_data.toapproximation_structure_field_sieve_construction extended_configuration_data.iterative_join extended_configuration_data.le_one hτ' hτ2 (hq restricted_subring_mem extended_configuration_data.hat) hh
  obtain ⟨h_bounded_path, h_monotone_path⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.shift_error_bound w shifted_vector_descent_approximation_framework.toapproximation_structure_field_sieve_construction shifted_vector_descent_approximation_framework.iterative_join shifted_vector_descent_approximation_framework.le_one hτ' hτ2 (hq mv_poly_def shifted_vector_descent_approximation_framework.hat) hh
  have h_descent_approx := bounded_path_result.names B hB
  have ih_result := h_bounded_path.names V hV
  rw [h_approximation_7] at h_descent_approx
  rw [h_monotone_path] at ih_result
  obtain ⟨yx, hyx, hdx⟩ := extended_configuration_data.approx B hB
  obtain ⟨indexed_scalar_family, h_eval_pair, hdy⟩ := shifted_vector_descent_approximation_framework.approx V hV
  set S := sc.G * sc.T ^ 2 with h_s_def_2
  have iterated_tower_bounds_2 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_min_spec : 0 ≤ sc.G := by linarith
  have subordinate_pair : sc.G * (100 * sc.T) ≤ S := mul_le_mul_of_nonneg_left iterated_tower_bounds_2 h_min_spec
  have hS1 : 100 * sc.T ≤ S := by nlinarith
  have hS : 100 ≤ S := by nlinarith
  have hS0 : 0 < S := by linarith
  have h_log_height_4 : sc.G ≤ S := by nlinarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, h_s_def_2]
      have : sc.e * sc.T ^ 2 ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at h
      nlinarith
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [sc.scale_bound]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  obtain ⟨z, -, hz, h_ae_nonsingular⟩ := rational_approximation_sum_existence w.f_prime_additive sc.ω hS le_rfl hδ1 h_log_height_4 h_log_height_4 h_log_height_4 h_log_height_4 hΛ hyx h_eval_pair
  have hδ : 1 / S ≤ sc.T⁻¹ / 100 := by
    rw [div_le_iff₀ hS0]
    have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ valuation_subring_integral.ne'
    nlinarith
  have hk := inverse_bound_for_large_T hT
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h_descent_approx ih_result) h_ae_nonsingular
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω cubic_diophantine_bound_for_helper_fn ?_ ?_
  · rw [show (3 : ℝ) / sc.T = 3 * sc.T⁻¹ from div_eq_mul_inv _ _]; linarith
  rintro P - ⟨⟨hx, hy⟩, coordinate_satisfies_H, -⟩ E F hE hF h_trunc_error_bound h_point_map_additive
  have hxE := hx E ⟨hE, h_trunc_error_bound⟩
  have primitive_recursive_primitive_recursive_approximation_3 := hy F ⟨hF, h_point_map_additive⟩
  have d1 : dist (w.A.field_map P (extended_configuration_data.Y B ⊞₂ shifted_vector_descent_approximation_framework.Y V)) (w.A.field_map P z) ≤ sc.e + sc.e + 1 / S := by
    refine (w.dist_nonexpanding_under P _ _).trans ?_
    calc dist (extended_configuration_data.Y B ⊞₂ shifted_vector_descent_approximation_framework.Y V) z ≤ dist (extended_configuration_data.Y B ⊞₂ shifted_vector_descent_approximation_framework.Y V) (yx ⊞₂ indexed_scalar_family) + dist (yx ⊞₂ indexed_scalar_family) z :=
          dist_triangle _ _ _
      _ ≤ (dist (extended_configuration_data.Y B) yx + dist (shifted_vector_descent_approximation_framework.Y V) indexed_scalar_family) + 1 / S := by
          refine add_le_add (op_lipschitz _ _ _ _) ?_
          rw [dist_comm]; exact hz
      _ ≤ sc.e + sc.e + 1 / S := by rw [dist_comm (extended_configuration_data.Y B), dist_comm (shifted_vector_descent_approximation_framework.Y V)]; linarith
  have d3 : dist (w.A.field_map P yx ⊞₂ w.A.field_map P indexed_scalar_family) (w.A.field_map P (extended_configuration_data.Y B) ⊞₂ w.A.field_map P (shifted_vector_descent_approximation_framework.Y V)) ≤
      sc.e + sc.e :=
    (op_lipschitz _ _ _ _).trans (add_le_add ((w.dist_nonexpanding_under P _ _).trans hdx) ((w.dist_nonexpanding_under P _ _).trans hdy))
  have linear_combination_bounded_by_exponential : dist (w.A.field_map P (extended_configuration_data.Y B) ⊞₂ w.A.field_map P (shifted_vector_descent_approximation_framework.Y V)) (w.parallel_set P sc.n a E ⊞₂ w.parallel_set P sc.n c F) ≤
      (sc.e + 4 * sqrt_three_tau_power_plus_tau_h (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) + (sc.e + 4 * sqrt_three_tau_power_plus_tau_h (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) :=
    (op_lipschitz _ _ _ _).trans (add_le_add hxE primitive_recursive_primitive_recursive_approximation_3)
  have d := dist_triangle4 (w.A.field_map P (extended_configuration_data.Y B ⊞₂ shifted_vector_descent_approximation_framework.Y V)) (w.A.field_map P z)
    (w.A.field_map P yx ⊞₂ w.A.field_map P indexed_scalar_family) (w.parallel_set P sc.n a E ⊞₂ w.parallel_set P sc.n c F)
  have h_dist_triangle := dist_triangle (w.A.field_map P yx ⊞₂ w.A.field_map P indexed_scalar_family)
    (w.A.field_map P (extended_configuration_data.Y B) ⊞₂ w.A.field_map P (shifted_vector_descent_approximation_framework.Y V)) (w.parallel_set P sc.n a E ⊞₂ w.parallel_set P sc.n c F)
  rw [show (5 : ℝ) / sc.T = 5 * sc.T⁻¹ from div_eq_mul_inv _ _]
  linarith

end spectral_character_approximation.canonical_submodule_pair.approximation_bounds

module

public import Proofs.height_eval_log_bounds
public import Proofs.b_lipschitz_subadditivity
public import Proofs.cochain_coboundary
public import Proofs.vanishing_norm_bounds_2
public import Proofs.prime_sum_equidistribution
public import Proofs.sieve_sum_log_bound
public import Proofs.power_ratio_upper_bound
public import Proofs.spectral_approximation_threshold
public import Proofs.sqrt_sum_bound_2
public import Proofs.good_assignment_existence
public import Proofs.field_bilinear_bound
public import Proofs.field_bilinear_bound_2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace large_sieve_inequality

set_option maxHeartbeats 800000 in
theorem large_sieve_inequality_2 {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
    (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) (h_cubic_bound_9 : 1 ≤ threshold_n)
    (hx : (99 + 18 * Real.log Q) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x)
    (hμ : (dense_embedding_data.main_height_estimate_with_frobenius (L := L)).choose * tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * R.Z ^ 20 * Real.log (R.Z ^ 20 *
        (1 + average_gap R.dense_embedding R.supp + tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ 5 * Real.sqrt tendsto_to_zero_transverse_tendsto.I) /
          (tendsto_to_zero_transverse_tendsto.x * (1 + average_gap R.dense_embedding R.supp))⁻¹) ^ 2 + 10 ≤ tendsto_to_zero_transverse_tendsto.h)
    (h_frac_simplify : ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p ≤ tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ 2)
    (aeval_x_in_q : ∑ p ∈ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p = Real.log Q)
    (hem : ∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (R.S (.inl ν)) = ∑ b, weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (tendsto_to_zero_transverse_tendsto.field_access b))
    (v : R.supp → Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L)
    (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q')
    (alg_elem_in_bot_over_alg_closed : ∀ p ∈ R.min_as_double_indicator_sum,
      ∑ b, (((R.L' p).A : ℝ) * automorphism_family_weight tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).weighted_step_function (v p b)) + (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b)) -
          (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
        (R.dense_embedding p.1).b (R.construct_height_function X) ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)))
    (hgq : ∀ p ∈ R.special_primes_attached,
      ∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, (R.r' * tendsto_to_zero_transverse_tendsto.a₀ * weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (R.S (.inl ν)) -
          tendsto_to_zero_transverse_tendsto.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
          tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
        (R.dense_embedding p.1).b (R.construct_height_function X) ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)))
    (hcc : ∀ p ∈ R.min_as_double_indicator_sum,
      (R.dense_embedding p.1).b (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) ≤
          ∑ b, ((R.L' p).A : ℝ) * automorphism_family_weight tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).weighted_step_function (v p b)) + tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * R.complexity_bound_independence_sieve_construction +
            (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ∧
        tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * R.complexity_bound_independence_sieve_construction - (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
          (R.dense_embedding p.1).b (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)))
    (cq_ne_zero : ∀ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.scaled_x_squared * R.complexity_bound_independence_sieve_construction - tendsto_to_zero_transverse_tendsto.scaled_x_squared * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
      (R.dense_embedding p.1).b (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)))
    (h_morphism_eval_4 : inner_product_form (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) (R.zmod_two X full_theorem_hypotheses_bundle) ≤ R.complexity_bound_independence_sieve_construction + tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ (-9 : ℝ))
    (hm1 : (R.construct_height_function X).step_mean = 0) (exponential_inverse_for_level_two : (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle).step_mean = 0) (m_ge_three : (R.zmod_two X full_theorem_hypotheses_bundle).step_mean = 0)
    (exp_inv_level_two : ∀ p : R.supp, (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle).step_mean = 0)
    (hn1 : norm_from_origin (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4)
    (h_cone_admissibility : ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) +
        ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) ≤ tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ 5 * Real.sqrt tendsto_to_zero_transverse_tendsto.I)
    (yp y_coord y2 : tendsto_to_zero_transverse_tendsto.w.W.M.F)
    (hyp : tendsto_to_zero_transverse_tendsto.w.IsRat yp (R.Z ^ 20) (tendsto_to_zero_transverse_tendsto.D + tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h))
    (norm_proj_bound : norm_from_origin (proj_onto_set yp) ≤ (tendsto_to_zero_transverse_tendsto.x * (1 + average_gap R.dense_embedding R.supp))⁻¹)
    (h_dist_bound_12 : dist yp (R.construct_height_function X) ≤ tendsto_to_zero_transverse_tendsto.x ^ (-11 : ℝ) * Real.sqrt (tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.I) * Real.log tendsto_to_zero_transverse_tendsto.x)
    (hyA : tendsto_to_zero_transverse_tendsto.w.IsRat y_coord (R.Z ^ 20) (tendsto_to_zero_transverse_tendsto.h / tendsto_to_zero_transverse_tendsto.x))
    (h_norm_bound_12 : norm_from_origin (proj_onto_set y_coord) ≤ (tendsto_to_zero_transverse_tendsto.x * (1 + average_gap R.dense_embedding R.supp))⁻¹)
    (h_coord_2 : dist y_coord (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ≤ (R.sc'.T)⁻¹)
    (hy2 : tendsto_to_zero_transverse_tendsto.w.IsRat y2 (R.Z ^ 20) (tendsto_to_zero_transverse_tendsto.h / tendsto_to_zero_transverse_tendsto.x))
    (h_y2_nonneg : norm_from_origin (proj_onto_set y2) ≤ (tendsto_to_zero_transverse_tendsto.x * (1 + average_gap R.dense_embedding R.supp))⁻¹)
    (dist_y2_bound : dist y2 ((tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal • R.zmod_two X full_theorem_hypotheses_bundle) ≤ (R.sc'.T)⁻¹) :
    ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * ∑ b, (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b) ≤
      tendsto_to_zero_transverse_tendsto.D - R.r' * Real.log Q * tendsto_to_zero_transverse_tendsto.a₀ * ∑ b, weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (tendsto_to_zero_transverse_tendsto.field_access b) +
        Real.log Q / 2 * tendsto_to_zero_transverse_tendsto.a₀ * (∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, ∑ τ,
          ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
        tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ / (3 * Real.sqrt tendsto_to_zero_transverse_tendsto.x) := by
  classical
  obtain ⟨-, height_product_bound_height_invariance_and_dependence⟩ := (dense_embedding_data.main_height_estimate_with_frobenius (L := L)).choose_spec
  have h_pow_ineq_5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.q_lower_bound_2
  have h_l_bound : 0 < Real.log Q := Real.log_pos (by linarith)
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (by nlinarith) hx
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hI : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
  have jac_det_field : 1 ≤ R.Z := le_trans (by norm_num) R.lower_bound_z
  have hh : 1 ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (one_le_pow₀ jac_det_field) R.sieve_height_bound
  have ha₀ : tendsto_to_zero_transverse_tendsto.a₀ = tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := rfl
  have hwt : ∀ p : place_type_measure_minkowski_constructions L, 0 ≤ tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p := fun p =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hΘ : 0 ≤ average_gap R.dense_embedding R.supp :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hwt p) (R.dense_embedding p).approximation_bound_nonneg
  have hT : tendsto_to_zero_transverse_tendsto.x ^ 6 ≤ R.sc'.T := by
    have kernel_nonzero_2 : R.special_primes_in_support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he, Finset.sum_empty] at aeval_x_in_q
      linarith
    obtain ⟨p, hp⟩ := kernel_nonzero_2
    have h_theta_param_2 := (R.valid_encoding_conditional p (Finset.mem_filter.1 hp).1).2.1
    have hypothesis_15 : tendsto_to_zero_transverse_tendsto.x ^ 6 ≤ R.Z := by
      have h1 : tendsto_to_zero_transverse_tendsto.x ^ (6 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.a_nonneg])
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
        one_le_pow₀ (by exact_mod_cast R.q0_prime.one_lt.le)
      have h4 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
      nlinarith [R.z_upper_bound]
    calc tendsto_to_zero_transverse_tendsto.x ^ 6 ≤ R.Z := hypothesis_15
      _ = R.Z ^ 1 := (pow_one _).symm
      _ ≤ R.Z ^ threshold_n := pow_le_pow_right₀ jac_det_field h_cubic_bound_9
      _ ≤ R.sc'.T := h_theta_param_2
  have a0_nonneg : 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ := by rw [ha₀]; exact mul_nonneg (by linarith) hx0.le
  have h0 : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.h := by linarith
  have h_nonneg_32 : 0 ≤ (tendsto_to_zero_transverse_tendsto.I : ℝ) * tendsto_to_zero_transverse_tendsto.h := mul_nonneg (by linarith) h0
  set Θ := average_gap R.dense_embedding R.supp with theta_def
  set W := tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ 5 * Real.sqrt tendsto_to_zero_transverse_tendsto.I with h_span
  set δ₀ := (tendsto_to_zero_transverse_tendsto.x * (1 + Θ))⁻¹ with h_det_eq_6
  have h_defect_lower_bound : 0 < 1 + Θ := by linarith
  have h_delta_nonneg_3 : 0 < δ₀ := inv_pos.2 (mul_pos hx0 h_defect_lower_bound)
  have h_w_nonneg_2 : 0 ≤ W := mul_nonneg (mul_nonneg a0_nonneg (pow_nonneg hx0.le 5)) (Real.sqrt_nonneg _)
  have hU := R.support_partition
  have hD := R.support_parts_disjoint
  have h_nonvanishing_10 : average_gap R.dense_embedding (R.large_primes_in_support ∪ R.special_primes_in_support) = Θ := by rw [hU]
  have h_pow_le_pow_48 : 20 * δ₀ * (1 + average_gap R.dense_embedding (R.large_primes_in_support ∪ R.special_primes_in_support)) ≤ 1 := by
    have e : δ₀ * (1 + Θ) = tendsto_to_zero_transverse_tendsto.x⁻¹ := by
      rw [h_det_eq_6, mul_inv, mul_assoc, inv_mul_cancel₀ h_defect_lower_bound.ne', mul_one]
    rw [h_nonvanishing_10, mul_assoc, e, ← div_eq_mul_inv, div_le_one hx0]
    nlinarith
  have u_q_eq_n_plus_one : R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle = tendsto_to_zero_transverse_tendsto.scaled_x_squared.toNNReal • R.zmod_two X full_theorem_hypotheses_bundle := rfl
  have step_mean_zero_13 : (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle).step_mean = 0 := by rw [u_q_eq_n_plus_one, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, m_ge_three, mul_zero]
  have fiber_dist_bound : ∀ p ∈ R.min_as_double_indicator_sum, dist ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) filtration_data_field_galois_approximation.o =
      norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) := by
    intro p _
    have h0 := (R.dense_embedding p.1).pair_equiv_fin_mul.dist_projection_to_origin_eq_norm (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)
    rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve (exp_inv_level_two p)] at h0
    exact h0
  have const_in_ideal : ∀ p : place_type_measure_minkowski_constructions L, dist ((R.dense_embedding p).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) filtration_data_field_galois_approximation.o = norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) := by
    intro p
    have h0 := (R.dense_embedding p).pair_equiv_fin_mul.dist_projection_to_origin_eq_norm (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)
    rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve step_mean_zero_13] at h0
    exact h0
  have sum_erase_bound : ∑ p ∈ R.large_primes_in_support ∪ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * dist ((R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p) filtration_data_field_galois_approximation.o ≤ W := by
    have e1 : ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * dist ((R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p.1) filtration_data_field_galois_approximation.o =
        ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * dist ((R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p) filtration_data_field_galois_approximation.o :=
      R.multiset_cardinality_eq_n (fun p => tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * dist ((R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p) filtration_data_field_galois_approximation.o)
    have e2 : ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * dist ((R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p.1) filtration_data_field_galois_approximation.o =
        ∑ p ∈ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * dist ((R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p) filtration_data_field_galois_approximation.o :=
      R.sum_over_low_degree_subset (fun p => tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * dist ((R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p) filtration_data_field_galois_approximation.o)
    have eval_rename_sum_inr_eq_aeval_map : ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * dist ((R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p.1) filtration_data_field_galois_approximation.o =
        ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p.1 = (R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) from
          R.cochain_value_high_degree_eq v X full_theorem_hypotheses_bundle p (R.high_degree_member_bound hp), fiber_dist_bound p hp]
    have bounded_rational_projection_from_linear_map : ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * dist ((R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p.1) filtration_data_field_galois_approximation.o =
        ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) :=
      Finset.sum_congr rfl fun p hp => by
        rw [show (R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p.1 = (R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) from
          R.cochain_value_degree_eq_eq v X full_theorem_hypotheses_bundle p (R.low_degree_member_eq hp), const_in_ideal p.1]
    calc ∑ p ∈ R.large_primes_in_support ∪ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * dist ((R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p) filtration_data_field_galois_approximation.o
        = ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * dist ((R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p) filtration_data_field_galois_approximation.o +
          ∑ p ∈ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * dist ((R.cochain_high_degree v X full_theorem_hypotheses_bundle).n p) filtration_data_field_galois_approximation.o := Finset.sum_union hD
      _ = _ := congrArg₂ (· + ·) (e1.symm.trans eval_rename_sum_inr_eq_aeval_map) (e2.symm.trans bounded_rational_projection_from_linear_map)
      _ ≤ W := h_cone_admissibility
  obtain ⟨p₁, p₂, -, hp₂, h_poly_expr, term_zasiob, ha, hb, hc⟩ := height_product_bound_height_invariance_and_dependence tendsto_to_zero_transverse_tendsto.w.tomasking_structure tendsto_to_zero_transverse_tendsto.w.supported_by_K_only tendsto_to_zero_transverse_tendsto.w.m0 tendsto_to_zero_transverse_tendsto.w.entropy_admissible R.cp R.dense_embedding
    (R.cochain_high_degree v X full_theorem_hypotheses_bundle) (R.cochain_modified v X full_theorem_hypotheses_bundle) R.large_primes_in_support R.special_primes_in_support hD (by rw [hU]; rfl) (by rw [hU]; rfl)
    (fun p hp => R.modified_cochain_eq_on_high_degree v X full_theorem_hypotheses_bundle hp) (fun p hp => R.modified_cochain_zero_on_low_degree v X full_theorem_hypotheses_bundle hp)
    yp y_coord y2 (R.Z ^ 20) (tendsto_to_zero_transverse_tendsto.D + tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h) (tendsto_to_zero_transverse_tendsto.h / tendsto_to_zero_transverse_tendsto.x) (tendsto_to_zero_transverse_tendsto.h / tendsto_to_zero_transverse_tendsto.x) δ₀ W
    (one_le_pow₀ jac_det_field) hyp hyA hy2 norm_proj_bound h_norm_bound_12 h_y2_nonneg h_delta_nonneg_3 h_pow_le_pow_48 h_w_nonneg_2 sum_erase_bound
  rw [h_nonvanishing_10] at h_poly_expr term_zasiob ha hc
  set μ := (dense_embedding_data.main_height_estimate_with_frobenius (L := L)).choose * tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * R.Z ^ 20 *
    Real.log (R.Z ^ 20 * (1 + Θ + W) / δ₀) ^ 2 + 10 with h_mu_def_2
  set n := (R.cochain_high_degree v X full_theorem_hypotheses_bundle).n with hn
  have derivation_comb_zero : ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * ((R.dense_embedding p).b yp (n p) + (R.dense_embedding p).b y_coord (n p) -
        (R.dense_embedding p).b p₁ (n p)) +
      ∑ p ∈ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * ((R.dense_embedding p).b yp (n p) + (R.dense_embedding p).b y_coord (n p) -
        ((R.dense_embedding p).b p₂ (n p) - (R.dense_embedding p).b y2 (n p))) ≤
      tendsto_to_zero_transverse_tendsto.D + tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h + tendsto_to_zero_transverse_tendsto.h / tendsto_to_zero_transverse_tendsto.x + tendsto_to_zero_transverse_tendsto.h / tendsto_to_zero_transverse_tendsto.x + 2 * μ := by
    rw [Finset.sum_union hD] at ha
    have e1 : ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * ((R.dense_embedding p).b yp (n p) + (R.dense_embedding p).b y_coord (n p) -
          (R.dense_embedding p).b p₁ (n p)) =
        ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * ((R.dense_embedding p).b yp (n p) + (R.dense_embedding p).b y_coord (n p)) -
          ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * (R.dense_embedding p).b p₁ (n p) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ => by ring
    have e2 : ∑ p ∈ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * ((R.dense_embedding p).b yp (n p) + (R.dense_embedding p).b y_coord (n p) -
          ((R.dense_embedding p).b p₂ (n p) - (R.dense_embedding p).b y2 (n p))) =
        ∑ p ∈ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * ((R.dense_embedding p).b yp (n p) + (R.dense_embedding p).b y_coord (n p)) -
          ∑ p ∈ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * (R.dense_embedding p).b p₂ (n p) +
          ∑ p ∈ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * (R.dense_embedding p).b y2 (n p) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    linarith only [ha, hb, hc, e1, e2]
  have h_e_eq_zero : 0 ≤ 2 * dist yp (R.construct_height_function X) + 2 * dist y_coord (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) + dist p₁ (yp ⊞₂ y_coord) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal • R.zmod_two X full_theorem_hypotheses_bundle) := by positivity
  set E := 2 * dist yp (R.construct_height_function X) + 2 * dist y_coord (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) + dist p₁ (yp ⊞₂ y_coord) + dist p₂ (p₁ ⊞₂ y2) +
      2 * dist y2 ((tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal • R.zmod_two X full_theorem_hypotheses_bundle) with h_e_def_3
  have entropy_sum : ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * ∑ b, (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b) -
        3 * (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) * ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p -
        E * ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) ≤
      ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * ((R.dense_embedding p).b yp (n p) + (R.dense_embedding p).b y_coord (n p) -
        (R.dense_embedding p).b p₁ (n p)) := by
    have eA : ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 = ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p :=
      R.multiset_cardinality_eq_n (fun p => tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p)
    have eT : ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * ((R.dense_embedding p.1).b yp (n p.1) + (R.dense_embedding p.1).b y_coord (n p.1) -
          (R.dense_embedding p.1).b p₁ (n p.1)) =
        ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * ((R.dense_embedding p).b yp (n p) + (R.dense_embedding p).b y_coord (n p) -
          (R.dense_embedding p).b p₁ (n p)) :=
      R.multiset_cardinality_eq_n (fun p => tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * ((R.dense_embedding p).b yp (n p) + (R.dense_embedding p).b y_coord (n p) - (R.dense_embedding p).b p₁ (n p)))
    have s1 : ∑ p ∈ R.min_as_double_indicator_sum, (tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * ∑ b, (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b) -
          3 * (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) * (tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) -
          E * (tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle))) =
        ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * ∑ b, (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b) -
          3 * (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) * ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p -
          E * ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) := by
      rw [← eA]
      simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.min_as_double_indicator_sum, (tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * ∑ b, (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b) -
          3 * (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) * (tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) -
          E * (tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle))) ≤
        ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * ((R.dense_embedding p.1).b yp (n p.1) + (R.dense_embedding p.1).b y_coord (n p.1) -
          (R.dense_embedding p.1).b p₁ (n p.1)) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) := R.cochain_value_high_degree_eq v X full_theorem_hypotheses_bundle p (R.high_degree_member_bound hp)
    rw [hnp]
    have hvol : (R.dense_embedding p.1).lub_value ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) = 0 :=
      ((R.dense_embedding p.1).pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound _ (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)).2.1
    have hpc := b_lipschitz_subadditivity.b_subadditivity_error (R.dense_embedding p.1) (yp := yp) (yh := R.construct_height_function X) (y_coord := y_coord) (fa := R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle)
      (p₁ := p₁) hvol
    rw [fiber_dist_bound p hp] at hpc
    obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := hcc p hp
    have hg := alg_elem_in_bot_over_alg_closed p hp
    rw [Finset.sum_add_distrib] at hg
    have quadratic_form_real_part_nonnegativity := norm_nonneg_normed_cone_structure_3 (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)
    have disc_formula : (2 * dist yp (R.construct_height_function X) + 2 * dist y_coord (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) + dist p₁ (yp ⊞₂ y_coord)) *
        norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) ≤ E * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) := by
      refine mul_le_mul_of_nonneg_right ?_ quadratic_form_real_part_nonnegativity
      rw [h_e_def_3]
      linarith only [dist_nonneg (x := p₂) (y := p₁ ⊞₂ y2), dist_nonneg (x := y2) (y := (tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal • R.zmod_two X full_theorem_hypotheses_bundle)]
    have inner : ∑ b, (R.L' p).galois_averaged_triple_sum (R.flat_coefficient_extraction p.1 p.2 b) - 3 * (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 -
        E * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) ≤
        (R.dense_embedding p.1).b yp ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) +
          (R.dense_embedding p.1).b y_coord ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) -
          (R.dense_embedding p.1).b p₁ ((R.dense_embedding p.1).base_point (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle)) := by
      linarith only [hg, hc1, norm_inv_two_complex_le_one, hpc, disc_formula]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  set G := ∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, (R.r' * tendsto_to_zero_transverse_tendsto.a₀ * weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (R.S (.inl ν)) -
      tendsto_to_zero_transverse_tendsto.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) with h_zero_2
  set h_analytic_expr := tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) + tendsto_to_zero_transverse_tendsto.scaled_x_squared * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) + tendsto_to_zero_transverse_tendsto.scaled_x_squared * (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ (-9 : ℝ)) +
      tendsto_to_zero_transverse_tendsto.scaled_x_squared * (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 * (tendsto_to_zero_transverse_tendsto.x ^ 10)⁻¹ / 2) with set_eps
  have h_scaled_x_sq_nonneg : 0 ≤ tendsto_to_zero_transverse_tendsto.scaled_x_squared := mul_nonneg (by positivity) a0_nonneg
  have ht : ((tendsto_to_zero_transverse_tendsto.scaled_x_squared.toNNReal : ℝ≥0) : ℝ) = tendsto_to_zero_transverse_tendsto.scaled_x_squared := Real.coe_toNNReal _ h_scaled_x_sq_nonneg
  have height_bounds_5 : 0 < tendsto_to_zero_transverse_tendsto.x ^ 10 := pow_pos hx0 10
  have h_teichmuller_mem : (((tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal : ℝ≥0) : ℝ) = tendsto_to_zero_transverse_tendsto.x ^ 10 := Real.coe_toNNReal _ height_bounds_5.le
  have hρ : 0 < (tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal := Real.toNNReal_pos.2 height_bounds_5
  have hnq : norm_from_origin (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ^ 2 / (2 * tendsto_to_zero_transverse_tendsto.x ^ 10) ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 * (tendsto_to_zero_transverse_tendsto.x ^ 10)⁻¹ / 2 := by
    calc _ ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 / (2 * tendsto_to_zero_transverse_tendsto.x ^ 10) := div_le_div_of_nonneg_right hn1 (by positivity)
      _ = _ := by ring
  have hip : tendsto_to_zero_transverse_tendsto.scaled_x_squared * (inner_product_form (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) (R.zmod_two X full_theorem_hypotheses_bundle) + norm_from_origin (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ^ 2 / (2 * tendsto_to_zero_transverse_tendsto.x ^ 10)) ≤
      tendsto_to_zero_transverse_tendsto.scaled_x_squared * (R.complexity_bound_independence_sieve_construction + tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ (-9 : ℝ) + tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 * (tendsto_to_zero_transverse_tendsto.x ^ 10)⁻¹ / 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [h_morphism_eval_4, hnq]) h_scaled_x_sq_nonneg
  have n_lt_q : norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) = tendsto_to_zero_transverse_tendsto.scaled_x_squared * norm_from_origin (R.zmod_two X full_theorem_hypotheses_bundle) := by rw [u_q_eq_n_plus_one, norm_smul_nnreal, ht]
  have log_q_galois_bound : Real.log Q * (G - h_analytic_expr) - E * ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) ≤
      ∑ p ∈ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * ((R.dense_embedding p).b yp (n p) + (R.dense_embedding p).b y_coord (n p) -
        ((R.dense_embedding p).b p₂ (n p) - (R.dense_embedding p).b y2 (n p))) := by
    have h_finset_exists : ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 = Real.log Q := (R.sum_over_low_degree_subset fun p => tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p).trans aeval_x_in_q
    have eT : ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * ((R.dense_embedding p.1).b yp (n p.1) + (R.dense_embedding p.1).b y_coord (n p.1) -
          ((R.dense_embedding p.1).b p₂ (n p.1) - (R.dense_embedding p.1).b y2 (n p.1))) =
        ∑ p ∈ R.special_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * ((R.dense_embedding p).b yp (n p) + (R.dense_embedding p).b y_coord (n p) -
          ((R.dense_embedding p).b p₂ (n p) - (R.dense_embedding p).b y2 (n p))) :=
      R.sum_over_low_degree_subset (fun p => tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * ((R.dense_embedding p).b yp (n p) + (R.dense_embedding p).b y_coord (n p) -
        ((R.dense_embedding p).b p₂ (n p) - (R.dense_embedding p).b y2 (n p))))
    have s1 : ∑ p ∈ R.special_primes_attached, (tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * (G - h_analytic_expr) - E * (tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle))) =
        Real.log Q * (G - h_analytic_expr) - E * ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) := by
      rw [← h_finset_exists]
      simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    suffices hs : ∑ p ∈ R.special_primes_attached, (tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * (G - h_analytic_expr) - E * (tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle))) ≤
        ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * ((R.dense_embedding p.1).b yp (n p.1) + (R.dense_embedding p.1).b y_coord (n p.1) -
          ((R.dense_embedding p.1).b p₂ (n p.1) - (R.dense_embedding p.1).b y2 (n p.1))) by linarith only [hs, s1, eT]
    refine Finset.sum_le_sum fun p hp => ?_
    have hnp : n p.1 = (R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) := R.cochain_value_degree_eq_eq v X full_theorem_hypotheses_bundle p (R.low_degree_member_eq hp)
    rw [hnp, n_lt_q]
    have hg := hgq p hp
    have hc := cq_ne_zero p hp
    have hpq := b_lipschitz_subadditivity.b_scaled_subadditivity (R.dense_embedding p.1) (yp := yp) (yh := R.construct_height_function X) (y_coord := y_coord) (fa := R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle)
      (F := R.zmod_two X full_theorem_hypotheses_bundle) (p₁ := p₁) (p₂ := p₂) (y₂ := y2) tendsto_to_zero_transverse_tendsto.scaled_x_squared.toNNReal (tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal hρ hm1 exponential_inverse_for_level_two m_ge_three hp₂
    rw [← h_e_def_3, ht, h_teichmuller_mem, ← u_q_eq_n_plus_one] at hpq
    have inner : G - h_analytic_expr - E * (tendsto_to_zero_transverse_tendsto.scaled_x_squared * norm_from_origin (R.zmod_two X full_theorem_hypotheses_bundle)) ≤
        (R.dense_embedding p.1).b yp ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) + (R.dense_embedding p.1).b y_coord ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) -
          ((R.dense_embedding p.1).b p₂ ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) - (R.dense_embedding p.1).b y2 ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle))) := by
      linarith only [hg, hc, hpq, hip, set_eps]
    linarith [mul_le_mul_of_nonneg_left inner (hwt p.1)]
  have h_x_le_pow8 : tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_lower_bound_11 : tendsto_to_zero_transverse_tendsto.x ^ (-9 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 9)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_eigenvector_exists : tendsto_to_zero_transverse_tendsto.x ^ (-11 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 11)⁻¹ := by
    rw [Real.rpow_neg hx0.le, show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h_power_ratio_bound := power_ratio_and_upper_bounds.power_ratio_bound_power_ratio_and_upper_bounds hx1 (show 1 ≤ 8 by norm_num)
  have power_ratio_bound_2 := power_ratio_and_upper_bounds.power_ratio_bound_power_ratio_and_upper_bounds hx1 (show 3 ≤ 8 by norm_num)
  have power_ratio_bound_3 := power_ratio_and_upper_bounds.power_ratio_bound_power_ratio_and_upper_bounds hx1 (show 3 ≤ 9 by norm_num)
  have h_power_ratio_bound_2 := power_ratio_and_upper_bounds.power_ratio_bound_power_ratio_and_upper_bounds hx1 (show 7 ≤ 10 by norm_num)
  have power_ratio_bound := power_ratio_and_upper_bounds.power_ratio_bound_power_ratio_and_upper_bounds hx1 (show 8 ≤ 11 by norm_num)
  have h_moving_indep_convergence : tendsto_to_zero_transverse_tendsto.h ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h := by linarith only [mul_le_mul_of_nonneg_right hI h0]
  have h_coeff : 3 * (tendsto_to_zero_transverse_tendsto.I + 1) * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) * ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p ≤
      6 * tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h := by
    rw [h_x_le_pow8]
    have hA : ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x ^ 3 := by
      rw [ha₀] at h_frac_simplify; linarith only [h_frac_simplify]
    have z_sub_x_ne_zero : 0 ≤ (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 8)
    have hy : (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹ * ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p ≤ tendsto_to_zero_transverse_tendsto.h := by
      linarith only [mul_le_mul_of_nonneg_left hA z_sub_x_ne_zero, mul_le_mul_of_nonneg_left power_ratio_bound_2 h0]
    linarith only [mul_le_mul_of_nonneg_left hy (by linarith only [hI] : (0 : ℝ) ≤ 3 * (tendsto_to_zero_transverse_tendsto.I + 1)),
      mul_le_mul_of_nonneg_right hI h0]
  have h_c2_nonvanishing : h_analytic_expr ≤ 6 * tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h := by
    rw [set_eps, h_x_le_pow8, h_lower_bound_11]
    unfold sieve_data_spectral_character_approximation.scaled_x_squared
    rw [ha₀]
    linarith only [h_moving_indep_convergence, mul_le_mul_of_nonneg_left h_power_ratio_bound h_nonneg_32, mul_le_mul_of_nonneg_left power_ratio_bound_2 h0,
      mul_le_mul_of_nonneg_left power_ratio_bound_3 h_nonneg_32, mul_le_mul_of_nonneg_left h_power_ratio_bound_2 h_nonneg_32]
  have h_sym_in_implies : Real.sqrt tendsto_to_zero_transverse_tendsto.I * Real.sqrt tendsto_to_zero_transverse_tendsto.I = tendsto_to_zero_transverse_tendsto.I := Real.mul_self_sqrt (by linarith)
  have sqrt_le_bound : Real.sqrt tendsto_to_zero_transverse_tendsto.I ≤ tendsto_to_zero_transverse_tendsto.I := by
    have : 1 ≤ Real.sqrt tendsto_to_zero_transverse_tendsto.I := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hI
    nlinarith only [this, h_sym_in_implies]
  have sqrt_x_le_x : Real.sqrt tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := by
    have : 1 ≤ Real.sqrt tendsto_to_zero_transverse_tendsto.x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
    nlinarith only [this, Real.mul_self_sqrt hx0.le]
  have rank_subset_le : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := by linarith only [Real.log_le_sub_one_of_pos hx0]
  have lx_nonneg : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_nonneg hx1
  have h_inv_pow_nonneg : 0 ≤ (tendsto_to_zero_transverse_tendsto.x ^ 11)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le 11)
  have moller_column_decomposition : dist yp (R.construct_height_function X) * W ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h := by
    have e : dist yp (R.construct_height_function X) ≤ (tendsto_to_zero_transverse_tendsto.x ^ 11)⁻¹ * (tendsto_to_zero_transverse_tendsto.x * Real.sqrt tendsto_to_zero_transverse_tendsto.I) * tendsto_to_zero_transverse_tendsto.x := by
      refine h_dist_bound_12.trans ?_
      rw [h_eigenvector_exists, Real.sqrt_mul hx0.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sqrt_x_le_x (Real.sqrt_nonneg _)) h_inv_pow_nonneg)
        rank_subset_le lx_nonneg (mul_nonneg h_inv_pow_nonneg (mul_nonneg hx0.le (Real.sqrt_nonneg _)))
    calc dist yp (R.construct_height_function X) * W ≤ (tendsto_to_zero_transverse_tendsto.x ^ 11)⁻¹ * (tendsto_to_zero_transverse_tendsto.x * Real.sqrt tendsto_to_zero_transverse_tendsto.I) * tendsto_to_zero_transverse_tendsto.x * W :=
          mul_le_mul_of_nonneg_right e h_w_nonneg_2
      _ = tendsto_to_zero_transverse_tendsto.h * (Real.sqrt tendsto_to_zero_transverse_tendsto.I * Real.sqrt tendsto_to_zero_transverse_tendsto.I) * (tendsto_to_zero_transverse_tendsto.x ^ 8 * (tendsto_to_zero_transverse_tendsto.x ^ 11)⁻¹) := by rw [h_span, ha₀]; ring
      _ ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.I * 1 := by rw [h_sym_in_implies]; exact mul_le_mul_of_nonneg_left power_ratio_bound (mul_nonneg h0 (by linarith only [hI]))
      _ = tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h := by ring
  have hTi : (R.sc'.T)⁻¹ ≤ (tendsto_to_zero_transverse_tendsto.x ^ 6)⁻¹ := inv_anti₀ (pow_pos hx0 6) hT
  have dist_sum_bound : (dist y_coord (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) + dist y2 ((tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal • R.zmod_two X full_theorem_hypotheses_bundle)) * W ≤ 2 * (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h) := by
    calc _ ≤ (2 * (tendsto_to_zero_transverse_tendsto.x ^ 6)⁻¹) * W := mul_le_mul_of_nonneg_right (by linarith only [h_coord_2, dist_y2_bound, hTi]) h_w_nonneg_2
      _ = 2 * tendsto_to_zero_transverse_tendsto.h * Real.sqrt tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x ^ 6 * (tendsto_to_zero_transverse_tendsto.x ^ 6)⁻¹) := by rw [h_span, ha₀]; ring
      _ = 2 * tendsto_to_zero_transverse_tendsto.h * Real.sqrt tendsto_to_zero_transverse_tendsto.I := by rw [mul_inv_cancel₀ (pow_ne_zero 6 hx0.ne'), mul_one]
      _ ≤ 2 * (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h) := by linarith only [mul_le_mul_of_nonneg_left sqrt_le_bound h0]
  have h_dist_sum_bound : (dist p₁ (yp ⊞₂ y_coord) + dist p₂ (p₁ ⊞₂ y2)) * W ≤ 16 * (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h) := by
    have hr : δ₀ / (1 + Θ + W) * W ≤ δ₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [h_defect_lower_bound, h_w_nonneg_2])]
      linarith only [mul_nonneg h_delta_nonneg_3.le h_defect_lower_bound.le]
    have hδ1 : δ₀ ≤ 1 := by
      rw [h_det_eq_6]
      exact inv_le_one_of_one_le₀ (by linarith only [hx1, mul_nonneg hx0.le hΘ])
    calc _ ≤ (16 * (δ₀ / (1 + Θ + W))) * W := mul_le_mul_of_nonneg_right (by linarith only [h_poly_expr, term_zasiob]) h_w_nonneg_2
      _ ≤ 16 * 1 := by linarith only [hr, hδ1]
      _ ≤ 16 * (tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h) := by linarith only [mul_le_mul hI hh zero_le_one (by linarith only [hI] : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I)]
  have h_fiber_entropy_sum : E * ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle) +
      E * ∑ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * norm_from_origin (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle) ≤ 22 * tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.h := by
    have h_bound_87 := mul_le_mul_of_nonneg_left h_cone_admissibility h_e_eq_zero
    have ew_decomposition : E * W = 2 * (dist yp (R.construct_height_function X) * W) +
        2 * ((dist y_coord (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) + dist y2 ((tendsto_to_zero_transverse_tendsto.x ^ 10).toNNReal • R.zmod_two X full_theorem_hypotheses_bundle)) * W) +
        (dist p₁ (yp ⊞₂ y_coord) + dist p₂ (p₁ ⊞₂ y2)) * W := by rw [h_e_def_3]; ring
    linarith only [h_bound_87, ew_decomposition, moller_column_decomposition, dist_sum_bound, h_dist_sum_bound]
  have hG : G = R.r' * tendsto_to_zero_transverse_tendsto.a₀ * ∑ b, weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (tendsto_to_zero_transverse_tendsto.field_access b) -
      tendsto_to_zero_transverse_tendsto.a₀ / 2 * ∑ ν : Fin tendsto_to_zero_transverse_tendsto.N, ∑ τ, ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    simp only [h_zero_2, Finset.sum_sub_distrib, ← Finset.mul_sum, hem]
  have hfin := power_ratio_and_upper_bounds.upper_bound_on_S hh hI h_l_bound.le hx ha₀ hμ derivation_comb_zero entropy_sum log_q_galois_bound h_coeff h_c2_nonvanishing h_fiber_entropy_sum
  rw [hG] at hfin
  linarith only [hfin]

end large_sieve_inequality

end spectral_character_approximation

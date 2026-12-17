module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.midpoint_closeness

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

private theorem integral_operator_scalar_left (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    weighted_integral_sum_additive_combinatorics_sieve n (c • a) b = c * weighted_integral_sum_additive_combinatorics_sieve n a b := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem integral_operator_scalar_right (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    weighted_integral_sum_additive_combinatorics_sieve n a (c • b) = c * weighted_integral_sum_additive_combinatorics_sieve n a b := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem convex_combination_bound_zmod_equidistribution_main (c : ℝ≥0) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : sieve_condition sc)
    (approx_cond_transform : w.field_sieve_data sc Q a) (h_approx_cond_9 : w.field_sieve_data sc Q (c • a))
    (approx_cond_min : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (a + c • a))) {h_cell_distance_bound_2 : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (a + c • a))}
    (h_zeta_pow : approximation_structure_zmod_equidistribution_main h_cell_distance_bound_2) {w_theta_transform : structure_with_cell_distance_bound w sc q a} {h_cauchy_bound : structure_with_cell_distance_bound w sc q (c • a)}
    (ha : approximation_structure_zmod_equidistribution_main w_theta_transform) (hca : approximation_structure_zmod_equidistribution_main h_cauchy_bound) : corner_distance_structure (approximation_data_field_sieve_construction.smul c w_theta_transform.toapproximation_data_field_sieve_construction) h_cauchy_bound.toapproximation_data_field_sieve_construction ((1 + c) * sieve_decay_power sc 2) := by
  intro X hX
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hc : (0 : ℝ) ≤ c := c.2
  obtain ⟨u, h_u_exists_2⟩ : ∃ u : ℝ, u = sc.T ^ (-(1 / 9 : ℝ)) := ⟨_, rfl⟩
  have hu0 : 0 < u := h_u_exists_2 ▸ Real.rpow_pos_of_pos valuation_subring_integral _
  have hu1 : u ≤ 1 := h_u_exists_2 ▸ Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have house_pow_le_pow_house : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 9 : ℝ) * k) := fun k => by
    rw [h_u_exists_2, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
  have h_im_sq_bound : 1 / sc.T = u ^ 9 := by
    rw [house_pow_le_pow_house]
    norm_num [Real.rpow_neg_one]
  have he1 : sieve_decay_power sc 1 = u ^ 3 := by
    rw [house_pow_le_pow_house, sieve_decay_power]
    norm_num
  have e2_intertwining : sieve_decay_power sc 2 = u := by
    rw [h_u_exists_2, sieve_decay_power]
    norm_num
  have pow_le_pow_8 : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_cube_le_square : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hna := abs_le.mp (ha.sq_norm_eq_integral_sq X hX)
  have hnca := abs_le.mp (hca.sq_norm_eq_integral_sq X hX)
  have hip := abs_le.mp (closeness_estimate_midpoint hQ pair_second_component hT approx_cond_transform h_approx_cond_9 approx_cond_min h_zeta_pow ha hca hX)
  rw [integral_operator_scalar_left, integral_operator_scalar_right] at hnca
  rw [integral_operator_scalar_right] at hip
  rw [h_im_sq_bound] at hna hnca
  rw [e2_intertwining] at hip
  set g := weighted_integral_sum_additive_combinatorics_sieve sc.n a a
  set A := norm_from_origin (w_theta_transform.Y X)
  set B := norm_from_origin (h_cauchy_bound.Y X)
  set P := inner_product_form (w_theta_transform.Y X) (h_cauchy_bound.Y X)
  have hd : dist ((approximation_data_field_sieve_construction.smul c w_theta_transform.toapproximation_data_field_sieve_construction).Y X) (h_cauchy_bound.toapproximation_data_field_sieve_construction.Y X) ^ 2 = (c : ℝ) ^ 2 * A ^ 2 + B ^ 2 - 2 * c * P := by
    show dist (c • w_theta_transform.Y X) (h_cauchy_bound.Y X) ^ 2 = _
    rw [dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inner_smul_left_nnreal]
    ring
  have h1 : (c : ℝ) ^ 2 * A ^ 2 ≤ (c : ℝ) ^ 2 * (g + u ^ 9) :=
    mul_le_mul_of_nonneg_left (by linarith [hna.2]) (sq_nonneg _)
  have h3 : 2 * c * ((c : ℝ) * g - u ^ 2 / 100) ≤ 2 * c * P :=
    mul_le_mul_of_nonneg_left (by linarith [hip.1]) (by positivity)
  have hsq : dist ((approximation_data_field_sieve_construction.smul c w_theta_transform.toapproximation_data_field_sieve_construction).Y X) (h_cauchy_bound.toapproximation_data_field_sieve_construction.Y X) ^ 2 ≤ ((1 + c) * sieve_decay_power sc 2) ^ 2 := by
    rw [hd, e2_intertwining]
    have ceiling_quotient_formula : ((c : ℝ) ^ 2 + 1) * u ^ 9 ≤ ((c : ℝ) ^ 2 + 1) * u ^ 2 :=
      mul_le_mul_of_nonneg_left pow_le_pow_8 (by positivity)
    have degree_formula_local_embedding_approximation : (c : ℝ) * (u ^ 2 / 100) ≤ (c : ℝ) * u ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) hc
    nlinarith [hnca.2]
  have hK : 0 ≤ (1 + (c : ℝ)) * sieve_decay_power sc 2 := by rw [e2_intertwining]; positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hK two_ne_zero).mp hsq

end spectral_character_approximation.zmod_equidistribution_main

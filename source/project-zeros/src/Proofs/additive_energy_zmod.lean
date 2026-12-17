module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.midpoint_closeness
public import Proofs.weighted_integral_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem additive_energy_bound_zmod_equidistribution_main (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : sieve_condition sc) (approx_cond_transform : w.field_sieve_data sc Q a)
    (h_approx_conditions_3 : w.field_sieve_data sc Q b) (h_approx_cond_sum : w.field_sieve_data sc Q (a + b))
    (h_approx_cond_16 : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • (a + b))) {h_sl2_triple : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • (a + b))}
    (h_sl2_matrix : approximation_structure_zmod_equidistribution_main h_sl2_triple)
    (h_approx_cond : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • ((a + b) + a))) {matroid_closure : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • ((a + b) + a))}
    (h_matroid_closure : approximation_structure_zmod_equidistribution_main matroid_closure)
    (h_approx_cond_10 : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • ((a + b) + b))) {row_transfer_result : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • ((a + b) + b))}
    (h_ring_hom_transfer : approximation_structure_zmod_equidistribution_main row_transfer_result) {w_theta_transform : structure_with_cell_distance_bound w sc q a} {h_cell_bound_b : structure_with_cell_distance_bound w sc q b}
    {h_cell_dist_bound : structure_with_cell_distance_bound w sc q (a + b)} (ha : approximation_structure_zmod_equidistribution_main w_theta_transform) (hb : approximation_structure_zmod_equidistribution_main h_cell_bound_b) (hab : approximation_structure_zmod_equidistribution_main h_cell_dist_bound) :
    corner_distance_structure (add w_theta_transform.toapproximation_data_field_sieve_construction h_cell_bound_b.toapproximation_data_field_sieve_construction) h_cell_dist_bound.toapproximation_data_field_sieve_construction (sieve_decay_power sc 2) := by
  unfold spectral_character_approximation.matrix_word_data.corner_distance_structure
  intro X hX
  show dist (w_theta_transform.Y X ⊞₂ h_cell_bound_b.Y X) (h_cell_dist_bound.Y X) ≤ sieve_decay_power sc 2
  have h_t_sq_ge_9 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) h_t_sq_ge_9
  have h_integrability_ab := weighted_integral_sum_algebra.integrability_a_b_over_mu approx_cond_transform.iterative_join.1 approx_cond_transform.iterative_join.1 approx_cond_transform.le_one approx_cond_transform.le_one approx_cond_transform.supp
  have integrability_result := weighted_integral_sum_algebra.integrability_a_b_over_mu approx_cond_transform.iterative_join.1 h_approx_conditions_3.iterative_join.1 approx_cond_transform.le_one h_approx_conditions_3.le_one approx_cond_transform.supp
  have integrability_a_b_over_mu_2 := weighted_integral_sum_algebra.integrability_a_b_over_mu h_approx_conditions_3.iterative_join.1 approx_cond_transform.iterative_join.1 h_approx_conditions_3.le_one approx_cond_transform.le_one h_approx_conditions_3.supp
  have integrability_2 := weighted_integral_sum_algebra.integrability_a_b_over_mu h_approx_conditions_3.iterative_join.1 h_approx_conditions_3.iterative_join.1 h_approx_conditions_3.le_one h_approx_conditions_3.le_one h_approx_conditions_3.supp
  have h_integral_sum := weighted_integral_sum_algebra.integrability_a_b_over_mu h_approx_cond_sum.iterative_join.1 approx_cond_transform.iterative_join.1 h_approx_cond_sum.le_one approx_cond_transform.le_one h_approx_cond_sum.supp
  have evaluate_component_dyadic_decoding := weighted_integral_sum_algebra.integrability_a_b_over_mu h_approx_cond_sum.iterative_join.1 h_approx_conditions_3.iterative_join.1 h_approx_cond_sum.le_one h_approx_conditions_3.le_one h_approx_cond_sum.supp
  have h_sum_additive : weighted_integral_sum_additive_combinatorics_sieve sc.n (a + b) a = weighted_integral_sum_additive_combinatorics_sieve sc.n a a + weighted_integral_sum_additive_combinatorics_sieve sc.n a b := by
    rw [weighted_integral_sum_algebra.symmetric_in_b, weighted_integral_sum_algebra.additive_in_third_arg _ _ _ _ h_integrability_ab integrability_result]
  have weighted_sum_add : weighted_integral_sum_additive_combinatorics_sieve sc.n (a + b) b = weighted_integral_sum_additive_combinatorics_sieve sc.n a b + weighted_integral_sum_additive_combinatorics_sieve sc.n b b := by
    rw [weighted_integral_sum_algebra.symmetric_in_b, weighted_integral_sum_algebra.additive_in_third_arg _ _ _ _ integrability_a_b_over_mu_2 integrability_2, weighted_integral_sum_algebra.symmetric_in_b sc.n b a]
  have C_implies : weighted_integral_sum_additive_combinatorics_sieve sc.n (a + b) (a + b) =
      weighted_integral_sum_additive_combinatorics_sieve sc.n a a + 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n a b + weighted_integral_sum_additive_combinatorics_sieve sc.n b b := by
    rw [weighted_integral_sum_algebra.additive_in_third_arg _ _ _ _ h_integral_sum evaluate_component_dyadic_decoding, h_sum_additive, weighted_sum_add]
    ring
  have h1 := closeness_estimate_midpoint hQ pair_second_component hT approx_cond_transform h_approx_conditions_3 h_approx_cond_16 h_sl2_matrix ha hb hX
  have h2 := closeness_estimate_midpoint hQ pair_second_component hT h_approx_cond_sum approx_cond_transform h_approx_cond h_matroid_closure hab ha hX
  have h3 := closeness_estimate_midpoint hQ pair_second_component hT h_approx_cond_sum h_approx_conditions_3 h_approx_cond_10 h_ring_hom_transfer hab hb hX
  rw [h_sum_additive] at h2
  rw [weighted_sum_add] at h3
  have n1 := ha.sq_norm_eq_integral_sq X hX
  have composite_ceil := hb.sq_norm_eq_integral_sq X hX
  have degree_triple := hab.sq_norm_eq_integral_sq X hX
  rw [C_implies] at degree_triple
  have key := weighted_integral_sum_algebra.midpoint_squared_distance_bound (u := w_theta_transform.Y X) (v := h_cell_bound_b.Y X) (z := h_cell_dist_bound.Y X) (η := 1 / sc.T)
    (δ := sieve_decay_power sc 2 ^ 2 / 100) (A := weighted_integral_sum_additive_combinatorics_sieve sc.n a a) (B := weighted_integral_sum_additive_combinatorics_sieve sc.n b b) (C := weighted_integral_sum_additive_combinatorics_sieve sc.n a b)
    (by linarith [(abs_le.mp n1).2]) (by linarith [(abs_le.mp composite_ceil).2]) (by linarith [(abs_le.mp degree_triple).2])
    (by linarith [(abs_le.mp h1).2]) (by linarith [(abs_le.mp h2).1]) (by linarith [(abs_le.mp h3).1])
  have field_descent_to_polynomial : (10 : ℝ) ^ 18 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have log_lower_bound : 0 < sc.T := by linarith [show (0 : ℝ) < 10 ^ 18 by positivity]
  have hu0 : 0 < sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_pos_of_pos log_lower_bound _
  have h_im_sq_bound : (sc.T ^ (-(1 / 9 : ℝ))) ^ 9 = 1 / sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul log_lower_bound.le]
    norm_num [Real.rpow_neg_one]
  have e2_intertwining : sieve_decay_power sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by
    unfold sieve_decay_power
    norm_num
  have hu1 : sc.T ^ (-(1 / 9 : ℝ)) ≤ 1 / 100 := by
    refine (pow_le_pow_iff_left₀ hu0.le (by norm_num) (by norm_num : (9 : ℕ) ≠ 0)).1 ?_
    rw [h_im_sq_bound, div_le_iff₀ log_lower_bound]
    nlinarith
  have hsq : dist (w_theta_transform.Y X ⊞₂ h_cell_bound_b.Y X) (h_cell_dist_bound.Y X) ^ 2 ≤ sieve_decay_power sc 2 ^ 2 := by
    refine key.trans ?_
    rw [← h_im_sq_bound, e2_intertwining]
    set u := sc.T ^ (-(1 / 9 : ℝ))
    have h7 : u ^ 7 ≤ 1 / 100 :=
      le_trans (pow_le_of_le_one hu0.le (by linarith) (by norm_num)) hu1
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith [mul_le_mul_of_nonneg_left h7 hu2]
  exact (pow_le_pow_iff_left₀ dist_nonneg (by rw [e2_intertwining]; positivity) two_ne_zero).1 hsq

end spectral_character_approximation.zmod_equidistribution_main

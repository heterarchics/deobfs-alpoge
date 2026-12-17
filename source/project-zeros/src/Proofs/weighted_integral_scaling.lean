module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_equidistribution_estimate
public import Proofs.weighted_integral_cone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.weighted_integral_smul_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem smul_scaling_weighted_integral_smul_bounds (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    weighted_integral_sum_additive_combinatorics_sieve n (c • a) (d • b) = (c : ℝ) * d * weighted_integral_sum_additive_combinatorics_sieve n a b := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem smul_commutes_with (c : ℝ≥0) (P : grid_function_type) (h η : ℝ) : (c • P).iterative_join h η = c • P.iterative_join h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [grid_function_type.iterative_join, hμ]

theorem dist_scaled_Y_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc q a) (J' : w.field_sieve_data sc q b) (c d : ℝ≥0) (hcd : c • a = d • b) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T) := by
  have h1 := J.squared_norm_approx_error_bound w hX
  have h2 := J'.squared_norm_approx_error_bound w hX
  have h3 := J.cross_inner_product_approx w J' hX
  set E := 100 * sc.e * sc.T with hE
  have h_e_eq_zero : 0 ≤ E := by
    have := sc.chain_edge_lengths_positive
    have : (0 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
    positivity
  have hG : (c : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n a a + (d : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n b b -
      2 * (c * d * weighted_integral_sum_additive_combinatorics_sieve sc.n a b) = 0 := by
    have e1 : (c : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n a a = weighted_integral_sum_additive_combinatorics_sieve sc.n (c • a) (c • a) := by
      rw [smul_scaling_weighted_integral_smul_bounds]; ring
    have e2 : (d : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n b b = weighted_integral_sum_additive_combinatorics_sieve sc.n (d • b) (d • b) := by
      rw [smul_scaling_weighted_integral_smul_bounds]; ring
    have eval_rename_sum_inr_eq_aeval_map : (c : ℝ) * d * weighted_integral_sum_additive_combinatorics_sieve sc.n a b = weighted_integral_sum_additive_combinatorics_sieve sc.n (c • a) (d • b) := by
      rw [smul_scaling_weighted_integral_smul_bounds]
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, hcd]
    ring
  have modular_difference_expression_derivative : dist (c • J.Y X) (d • J'.Y X) ^ 2 =
      (c : ℝ) ^ 2 * norm_from_origin (J.Y X) ^ 2 + (d : ℝ) ^ 2 * norm_from_origin (J'.Y X) ^ 2 - 2 * (c * d * inner_product_form (J.Y X) (J'.Y X)) := by
    have hip : inner_product_form (c • J.Y X) (d • J'.Y X) = c * d * inner_product_form (J.Y X) (J'.Y X) := by
      rw [smul_invariant_dist]
    rw [← hip]
    unfold inner_product_form
    rw [norm_smul_nnreal, norm_smul_nnreal]
    ring
  have hc0 : (0 : ℝ) ≤ c := c.2
  have moller_character_formula : (0 : ℝ) ≤ d := d.2
  have hb1 := abs_le.1 h1
  have hb2 := abs_le.1 h2
  have h_growth_bound_13 := abs_le.1 h3
  have hsq : dist (c • J.Y X) (d • J'.Y X) ^ 2 ≤ (((c : ℝ) + d) * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h_e_eq_zero, modular_difference_expression_derivative]
    have ceiling_quotient_formula : (c : ℝ) ^ 2 * norm_from_origin (J.Y X) ^ 2 ≤ (c : ℝ) ^ 2 * (weighted_integral_sum_additive_combinatorics_sieve sc.n a a + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have degree_formula_local_embedding_approximation : (d : ℝ) ^ 2 * norm_from_origin (J'.Y X) ^ 2 ≤ (d : ℝ) ^ 2 * (weighted_integral_sum_additive_combinatorics_sieve sc.n b b + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have unit_shift_lemma : (c : ℝ) * d * (weighted_integral_sum_additive_combinatorics_sieve sc.n a b - E) ≤ c * d * inner_product_form (J.Y X) (J'.Y X) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 moller_character_formula)
    nlinarith [hG]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (add_nonneg hc0 moller_character_formula) (Real.sqrt_nonneg _))
    (by norm_num)).1 hsq

theorem kernel_bounded_by_one_step_function_properties_3 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : sieve_construction_estimates.op_a r η k₀ i j k ≤ 1 := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

theorem zero_for_large_j {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (hj : r ≤ j) (k : ℤ) :
    sieve_construction_estimates.op_a r η k₀ i j k = 0 := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
  split_ifs with h1 h2 h3
  · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hr']
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  · omega
  · rfl
  · rfl

theorem nonzero_k_range {r : ℕ} {η : ℝ} {k₀ : ℤ} (hη : 0 < η) (hk₀ : k₀ ≤ 0) (i j : ℕ) (k : ℤ) (h : sieve_construction_estimates.op_a r η k₀ i j k ≠ 0) :
    k₀ ≤ k ∧ k < log_two_over_eta_ceil η := by
  unfold sieve_construction_estimates.op_a at h
  unfold log_two_over_eta_ceil
  split_ifs at h with h1 h2
  · exact ⟨le_trans hk₀ h1.1, h1.2⟩
  · refine ⟨h2.1, lt_of_lt_of_le h2.2 ?_⟩
    exact Int.ceil_nonneg (div_pos (Real.log_pos one_lt_two) hη).le
  all_goals exact absurd rfl h

theorem smul_P_satisfies {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : large_params_struct h η β r k₀) {P : grid_function_type} {i : ℕ} (c : ℝ≥0) (hc : c ≤ 1)
    (max_reverse_upper_2 : ∀ j k, (P j k : ℝ) ≤ r * ((P j k : ℝ) - P (j + 1) k))
    (hle : ∀ j k, P j k ≤ sieve_construction_estimates.op_a r η k₀ i j k) :
    (c • P).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.h_r_ge_one_2
  have hanti : ∀ k, Antitone fun j => P j k := by
    intro k
    refine antitone_nat_of_succ_le fun j => ?_
    have h1 := max_reverse_upper_2 j k
    have h0 : (0 : ℝ) ≤ P j k := (P j k).2
    have : ((P (j + 1) k : ℝ≥0) : ℝ) ≤ P j k := by
      by_contra hlt
      push Not at hlt
      have : (r : ℝ) * ((P j k : ℝ) - P (j + 1) k) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
      linarith
    exact_mod_cast this
  refine ⟨fun k j j' j_eq_j_prime => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hanti k j_eq_j_prime
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc ((hle j k).trans (kernel_bounded_by_one_step_function_properties_3 r η k₀ i j k))
      _ = 1 := one_mul 1
  · simp only [Pi.smul_apply, smul_eq_mul]
    have := le_antisymm ((hle j k).trans (zero_for_large_j hN.h_r_ge_one_2 η k₀ i j hj k).le) (by positivity)
    rw [this, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul] at hjk
    have hP : P j k ≠ 0 := fun h0 => hjk (by rw [h0, mul_zero])
    refine nonzero_k_range (r := r) hN.h_eta_pos_4 hN.k_nonpositive i j k fun h0 => hP ?_
    exact le_antisymm ((hle j k).trans h0.le) (by positivity)

end spectral_character_approximation.main_sieve_estimate.weighted_integral_smul_bounds

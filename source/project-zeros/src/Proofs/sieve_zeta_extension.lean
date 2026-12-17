module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.convolution_distance
public import Proofs.sieve_approximation_error
public import Proofs.entropy_sqrt_inequalities
public import Proofs.modular_measure_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem exists_zeta_with_given_properties (hT : sieve_condition sc) {q : ℕ} [NeZero q] (h_q_exists_3 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc q a) : ∃ ζ : structure_with_cell_distance_bound w sc q a, ζ.toapproximation_data_field_sieve_construction = J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction ∧ approximation_structure_zmod_equidistribution_main ζ := by
  obtain ⟨-, -, h_e2_nonneg⟩ := hT
  have h_sc_lower_bound := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = sc.T⁻¹ := ⟨_, rfl⟩
  have height_of_finite_family_nonneg : 0 < t := by rw [ht]; positivity
  have height_eq_one_when_in_ring : t ≤ 1 / 100 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) h_sc_lower_bound
  have htT : t * sc.T = 1 := by rw [ht, inv_mul_cancel₀ valuation_subring_integral.ne']
  have house_one_le_one_house_function_and_theta_polynomials : 1 / sc.T = t := by rw [ht, one_div]
  have he : sc.e ≤ t ^ 20 := by
    have h : sc.T ^ (-20 : ℝ) = t ^ 20 := by
      rw [Real.rpow_neg valuation_subring_integral.le, ht, inv_pow, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← h]; exact h_e2_nonneg
  have h_pow_le_pow_48 : t ^ 20 ≤ t ^ 2 := pow_le_pow_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num)
  have u_pow_pos : t ^ 19 ≤ t ^ 2 := pow_le_pow_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num)
  have h_ramification_tower : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have h1 : 100 * sc.e * sc.T ≤ 100 * t ^ 20 * sc.T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) valuation_subring_integral.le
    have h2 : 100 * t ^ 20 * sc.T = 100 * t ^ 19 := by
      rw [show 100 * t ^ 20 * sc.T = 100 * t ^ 19 * (t * sc.T) by ring, htT, mul_one]
    rw [house_one_le_one_house_function_and_theta_polynomials]
    nlinarith
  refine ⟨{ toapproximation_data_field_sieve_construction := J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction, cell := ?_ }, rfl, ⟨fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩⟩
  · intro Q _ hQ h_log_eq J' B X hBX
    have h_proper_analytic_36 : uniform_random_variable (shifted_pair B X) := hBX
    obtain ⟨h_bounded_2, h_det_unit, h_indep_pair_18⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_analytic_36
    have deriv_u_eq_one : uniform_random_variable (shift_label B (lift_vec_to_O X)) :=
      independent_family_measure.indep_fst (h_proper_analytic_36.add_shift (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
    have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have q_over_q_bound : (q : ℝ) / Q ≤ t ^ 10 := by
      rw [div_le_iff₀ h_log_height_nonneg_2]
      have eval_sum_result : t ^ 10 * sc.T ^ 10 = 1 := by rw [← mul_pow, htT, one_pow]
      calc (q : ℝ) = t ^ 10 * ((q : ℝ) * sc.T ^ 10) := by rw [mul_left_comm, eval_sum_result, mul_one]
        _ ≤ t ^ 10 * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
    have h_mem_3 : q ≤ Q := by
      have h1 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      exact_mod_cast h1.trans hQ
    have h_discrepancy_bound : probability_x (fun o => lift_vec_to_O (shift_label B (lift_vec_to_O X)) o ≠ (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) (B o) + lift_vec_to_O X o) ≤
        (q : ℝ) / Q := by
      refine (additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.measure_mono_modular_arithmetic_and_measure_bounds (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have h_aeval_zero_2 : (X ω).val < q := ZMod.val_lt _
        have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
          rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hV : (shift_label B (lift_vec_to_O X) ω).val = (B ω).val + (X ω).val := by
          show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
          rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
        show (((shift_label B (lift_vec_to_O X) ω).val : ℕ) : ℤ) = (((B ω).val : ℕ) : ℤ) + (((X ω).val : ℕ) : ℤ)
        rw [hV]
        push_cast
        ring
      · refine (additive_combinatorics_sieve.modular_arithmetic_and_measure_bounds.val_lower_bound_measure h_bounded_2 (Q - q)).trans ?_
        rw [Nat.sub_sub_self h_mem_3]
    have hcard : (Fintype.card (ZMod Q) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log h_log_height_nonneg_2).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
    have het : sc.e / sc.T ≤ t ^ 2 := by
      rw [div_eq_mul_inv, ← ht, sq]
      exact mul_le_mul_of_nonneg_right (he.trans (pow_le_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num))) height_of_finite_family_nonneg.le
    have h_tau_le_pow : sc.τ ≤ t ^ 8 := by
      refine sc.tau_le_bound_2.trans ?_
      calc (sc.e / sc.T) ^ 4 ≤ (t ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) het 4
        _ = t ^ 8 := by ring
    have eval_sum_result : t ^ 10 ≤ t ^ 8 := pow_le_pow_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num)
    have z_sub_x_ne_zero : t ^ 8 ≤ t ^ 2 := pow_le_pow_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num)
    have hx0 : 0 ≤ (q : ℝ) / Q + sc.τ := add_nonneg (by positivity) sc.tau_positive_2.le
    have h_x_le_pow8 : (q : ℝ) / Q + sc.τ ≤ 2 * t ^ 8 := by linarith
    have height_of_pair_u_one : t ^ 2 ≤ t := by nlinarith
    have h_tau0_nonneg : (q : ℝ) / Q + sc.τ ≤ 1 / 2 := by linarith
    have hd := convolution_distance.convolution_distance_bound w J' J h_bounded_2.1 hcard h_det_unit h_indep_pair_18.symm
      (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) deriv_u_eq_one h_tau0_nonneg h_discrepancy_bound
    have hsx : √((q : ℝ) / Q + sc.τ) ≤ t := by
      have h_kronecker_le : 2 * t ^ 8 ≤ t ^ 2 := by
        have reduction_coordinate_height_dichotomy : t ^ 6 ≤ 1 / 100 := (pow_le_of_le_one height_of_finite_family_nonneg.le (by linarith) (by norm_num)).trans height_eq_one_when_in_ring
        have mul_nonneg_bound : t ^ 8 = t ^ 2 * t ^ 6 := by ring
        rw [mul_nonneg_bound]
        nlinarith [sq_nonneg t]
      rw [← Real.sqrt_sq height_of_finite_family_nonneg.le]
      exact Real.sqrt_le_sqrt (by linarith)
    have h_prod_ne_zero : ((q : ℝ) / Q + sc.τ) * sc.T ≤ √((q : ℝ) / Q + sc.τ) := by
      have hs : √((q : ℝ) / Q + sc.τ) * sc.T ≤ 1 := by
        rw [← htT]; exact mul_le_mul_of_nonneg_right hsx valuation_subring_integral.le
      calc ((q : ℝ) / Q + sc.τ) * sc.T = √((q : ℝ) / Q + sc.τ) * (√((q : ℝ) / Q + sc.τ) * sc.T) := by
            rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √((q : ℝ) / Q + sc.τ) * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = √((q : ℝ) / Q + sc.τ) := mul_one _
    have hf := entropy_linear_bound_under_constraints hx0 (sq_nonneg t) h_tau0_nonneg (by rw [← pow_mul]; exact h_x_le_pow8) h_prod_ne_zero
    have hfin : dist (J'.Y (shift_label B (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) (J.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ 1 / sc.T := by
      rw [house_one_le_one_house_function_and_theta_polynomials]
      nlinarith
    exact hfin
  · exact (J.squared_norm_approx_error_bound w hX).trans h_ramification_tower
  · exact (J.single_char_sum_approximation w hX).trans h_ramification_tower
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy, hd.trans sc.linear_log_cubic_bound⟩

end spectral_character_approximation.zmod_equidistribution_main

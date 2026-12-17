module

public import Proofs.weighted_smul_module

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.sieve_distance_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

set_option maxHeartbeats 800000 in
theorem approximate_distance_inequality {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {x x' : w.A.M.F}
    (hx : w.approximation_sequence x (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T))
    (hx' : w.approximation_sequence x' (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T)) :
    sc.ω.weight_exception_sum_bound (zmod_equidistribution_main.sieve_decay_power sc 5 / 4) fun P => dist x x' ≤ dist (w.A.field_map P x) (w.A.field_map P x') + 2 * zmod_equidistribution_main.sieve_decay_power sc 3 := by
  classical
  set T := sc.T with ht_def
  set G := sc.G with h_zero_2
  set u : ℝ := T ^ (1 / 100 : ℝ) with hu
  set R : ℝ := 2 * u * G with hR
  set B : ℝ := R ^ 9 / 10 ^ 9 with hB
  set eval_rename_sum_inr_eq_aeval_map := zmod_equidistribution_main.sieve_decay_power sc 3 with h_eval_rename_eq
  set bounded_height_and_index_main_implication := zmod_equidistribution_main.sieve_decay_power sc 5 with h_bounded_height_def
  have h_sc_lower_bound : (100 : ℝ) ≤ T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : T ≤ G := sc.t_upper_bound
  have valuation_subring_integral : 0 < T := by linarith
  have type_nonempty : T ≠ 0 := valuation_subring_integral.ne'
  have analytic_approx : 1 ≤ T := by linarith
  have h_min_spec : 0 < G := by linarith
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have hu1 : 1 ≤ u := Real.one_le_rpow analytic_approx (by norm_num)
  have hu_basis : u ≤ T := by
    calc u ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = T := Real.rpow_one T
  have r_nonneg : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) h_min_spec.le
  have h_eventually_bound_2 : R ≤ 2 * G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (hu_basis.trans h_ideal_gen_prop) h_min_spec.le
    rw [hR]; nlinarith
  set S : ℝ := R + 1 with hS
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have nonempty_set : S ≠ 0 := hS0.ne'
  have h_s_le_bound : S ≤ 3 * G ^ 2 := by nlinarith
  set δ : ℝ := 1 / T ^ 2 with hδ
  have h_delta_nonneg_3 : 0 < δ := div_pos one_pos (pow_pos valuation_subring_integral 2)
  have delta_in_t : δ ≤ 1 / T := by
    rw [hδ, div_le_div_iff₀ (pow_pos valuation_subring_integral 2) valuation_subring_integral]; nlinarith
  have hRS : R + 2 * δ ≤ S := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ valuation_subring_integral (by norm_num)]; linarith
    linarith
  set L := Real.log T with hL
  have h_growth_bound_8 : T = Real.exp L := (Real.exp_log valuation_subring_integral).symm
  have gram_det : 5000 ≤ L := by
    have field_descent_to_polynomial : (10 : ℝ) ^ 5000 ≤ T := eval2_homogeneous_scaling_compatible_embedding_lifting.1
    have eval_sum_result : (1 : ℝ) ≤ Real.log 10 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h := Real.log_le_log (by positivity) field_descent_to_polynomial
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_ratio_bound_6 : eval_rename_sum_inr_eq_aeval_map = Real.exp (L * (-(1 / 27))) := by
    rw [h_eval_rename_eq]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 3)) = _
    rw [Real.rpow_def_of_pos valuation_subring_integral]
    norm_num
    all_goals exact hL.symm
  have h_e_sq_le_iterate : bounded_height_and_index_main_implication = Real.exp (L * (-(1 / 243))) := by
    rw [h_bounded_height_def]
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    rw [Real.rpow_def_of_pos valuation_subring_integral]
    norm_num
    all_goals exact hL.symm
  have h_eval_pos : 0 < eval_rename_sum_inr_eq_aeval_map := by rw [h_ratio_bound_6]; exact Real.exp_pos _
  have h_reindex_eq : 1 / T = Real.exp (-L) := by
    rw [Real.exp_neg, ← h_growth_bound_8, one_div]
  have inverse_t_bound_2 : 1 / T ≤ eval_rename_sum_inr_eq_aeval_map := by
    rw [h_reindex_eq, h_ratio_bound_6]; exact Real.exp_le_exp.2 (by linarith)
  have sigma_zero_result : 0 < 1 / T := div_pos one_pos valuation_subring_integral
  have h_inv_t_bound_6 : 1 / T ≤ bounded_height_and_index_main_implication := by
    rw [h_reindex_eq, h_e_sq_le_iterate]; exact Real.exp_le_exp.2 (by linarith)
  have pow_k_eq_16 : 16 / T ≤ eval_rename_sum_inr_eq_aeval_map := by
    have hsplit : Real.exp (L * (-(1 / 27))) = Real.exp (-L) * Real.exp (L * (26 / 27)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h_det_norm_lower_bound : (16 : ℝ) ≤ Real.exp (L * (26 / 27)) := by
      linarith [Real.add_one_le_exp (L * (26 / 27))]
    have h' : 16 / T = Real.exp (-L) * 16 := by rw [div_eq_mul_one_div, h_reindex_eq]; ring
    rw [h', h_ratio_bound_6, hsplit]
    exact mul_le_mul_of_nonneg_left h_det_norm_lower_bound (Real.exp_pos _).le
  set K : ℝ := eval_rename_sum_inr_eq_aeval_map ^ 2 / (32 * S) with hK
  have hK0 : 0 < K := div_pos (pow_pos h_eval_pos 2) (by linarith)
  have const_fn_bound : G * T ≤ G / sc.e := by
    rw [le_div_iff₀ sc.chain_edge_lengths_positive]
    have h1 : sc.e * T ≤ 1 := by
      have := sc.linear_log_cubic_bound
      rw [le_div_iff₀ valuation_subring_integral] at this
      linarith
    nlinarith
  have h_trivial_implies_inclusion : (G * T) ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ (by positivity) const_fn_bound 20).trans sc.scale_bound
  have h_norm_nonzero : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) h_trivial_implies_inclusion
  have h_log_cubed_eq_2 : (B + B + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ bounded_height_and_index_main_implication / 4 := by
    rw [div_le_iff₀ (mul_pos hK0 h_norm_nonzero)]
    have hB' : B ≤ 512 * G ^ 18 := by
      have h1 : B ≤ R ^ 9 := div_le_self (pow_nonneg r_nonneg 9) (by norm_num)
      have h2 : R ^ 9 ≤ (2 * G ^ 2) ^ 9 := pow_le_pow_left₀ r_nonneg h_eventually_bound_2 9
      calc B ≤ _ := h1.trans h2
        _ = 512 * G ^ 18 := by ring
    have h_basic_open : 2 * S / δ = 2 * S * T ^ 2 := by rw [hδ]; field_simp
    have iterated_tower_bounds_2 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 2
    have hS2 : S ^ 2 ≤ 9 * G ^ 4 :=
      (pow_le_pow_left₀ hS0.le h_s_le_bound 2).trans (le_of_eq (by ring))
    have gram_det_to_integrality : G ^ 6 ≤ G ^ 18 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    have hmid : 2000 * S * (2 * S / δ) ≤ 36000 * G ^ 18 := by
      rw [h_basic_open]
      calc 2000 * S * (2 * S * T ^ 2) = 4000 * S ^ 2 * T ^ 2 := by ring
        _ ≤ 4000 * (9 * G ^ 4) * G ^ 2 := by gcongr
        _ = 36000 * G ^ 6 := by ring
        _ ≤ 36000 * G ^ 18 := by gcongr
    have ideal_restriction_norm_bound : 10 ^ 5 * G ^ 18 ≤ bounded_height_and_index_main_implication / 4 * (K * sc.ω.Λ) := by
      have heq : bounded_height_and_index_main_implication / 4 * (K * sc.ω.Λ) = bounded_height_and_index_main_implication * eval_rename_sum_inr_eq_aeval_map ^ 2 * sc.ω.Λ / (128 * S) := by
        rw [hK]; field_simp; ring
      rw [heq, le_div_iff₀ (by linarith)]
      have t_pow_seventeen_bound : (384 * 10 ^ 5 : ℝ) ≤ T ^ 17 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_sc_lower_bound 17)
      have group_power_bound : 0 ≤ G ^ 20 := by positivity
      calc 10 ^ 5 * G ^ 18 * (128 * S) ≤ 10 ^ 5 * G ^ 18 * (128 * (3 * G ^ 2)) := by gcongr
        _ = (384 * 10 ^ 5) * G ^ 20 := by ring
        _ ≤ T ^ 17 * G ^ 20 := mul_le_mul_of_nonneg_right t_pow_seventeen_bound group_power_bound
        _ = (1 / T) * (1 / T) ^ 2 * (G * T) ^ 20 := by field_simp
        _ ≤ bounded_height_and_index_main_implication * eval_rename_sum_inr_eq_aeval_map ^ 2 * sc.ω.Λ := by
          have h1 : (1 / T) * (1 / T) ^ 2 ≤ bounded_height_and_index_main_implication * eval_rename_sum_inr_eq_aeval_map ^ 2 :=
            mul_le_mul h_inv_t_bound_6 (pow_le_pow_left₀ sigma_zero_result.le inverse_t_bound_2 2) (by positivity)
              (sigma_zero_result.le.trans h_inv_t_bound_6)
          exact mul_le_mul h1 h_trivial_implies_inclusion (by positivity) (mul_nonneg (sigma_zero_result.le.trans h_inv_t_bound_6) (sq_nonneg _))
    have h_pow_nonneg_3 : 0 ≤ G ^ 18 := by positivity
    linarith
  obtain ⟨y, z, hy, hz, -, -, -, h_ae_nonsingular⟩ := w.sum_approximation_with_local_control hx hx' h_delta_nonneg_3 hRS hRS
  refine (h_ae_nonsingular sc.ω K hK0).mono sc.ω h_log_cubed_eq_2 fun P _ hP => ?_
  obtain ⟨-, hP2⟩ := hP
  have h_eight_s_k : 8 * S * K = (eval_rename_sum_inr_eq_aeval_map / 2) ^ 2 := by rw [hK]; field_simp; ring
  rw [h_eight_s_k] at hP2
  have moller_character_formula : 0 ≤ dist y z := dist_nonneg
  have ha0 : 0 ≤ dist (w.A.field_map P y) (w.A.field_map P z) := dist_nonneg
  have hc0 : 0 ≤ eval_rename_sum_inr_eq_aeval_map / 2 := by linarith
  have hsq : dist y z ^ 2 ≤ (dist (w.A.field_map P y) (w.A.field_map P z) + eval_rename_sum_inr_eq_aeval_map / 2) ^ 2 := by
    nlinarith [mul_nonneg ha0 hc0]
  have hyz : dist y z ≤ dist (w.A.field_map P y) (w.A.field_map P z) + eval_rename_sum_inr_eq_aeval_map / 2 := by
    by_contra hcon
    push_neg at hcon
    have h := mul_self_lt_mul_self (add_nonneg ha0 hc0) hcon
    rw [← sq, ← sq] at h
    linarith
  have hr1 := w.dist_nonexpanding_under P y x
  have norm_inv_two_real_le_one := w.dist_nonexpanding_under P z x'
  have h4 := dist_triangle4 x y z x'
  have height_upper_bound_2 := dist_triangle4 (w.A.field_map P y) (w.A.field_map P x) (w.A.field_map P x') (w.A.field_map P z)
  have c1 : dist x y = dist y x := dist_comm _ _
  have c2 : dist (w.A.field_map P x') (w.A.field_map P z) = dist (w.A.field_map P z) (w.A.field_map P x') := dist_comm _ _
  have alpha_plus_three_le_two_pow_i_two : 2 / T = 2 * (1 / T) := by ring
  have choice_combined_upper_bound : 16 / T = 16 * (1 / T) := by ring
  linarith

end spectral_character_approximation.sieve_equidistribution.sieve_distance_bounds

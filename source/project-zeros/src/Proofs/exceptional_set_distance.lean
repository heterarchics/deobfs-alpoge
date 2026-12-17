module

public import Proofs.weight_function_core_map
public import Proofs.weighted_entropy_defs
public import Proofs.modular_approximation_bounds
public import Proofs.error_bound_adjustment
public import Proofs.weighted_prime_exception_bound
public import Proofs.approximate_linear_combination
public import Proofs.rational_approx_predicate
public import Proofs.measure_convolution_sieve
public import Proofs.zmod_lift_independence
public import Proofs.polynomial_log_bounds
public import Proofs.convolution_weight_structure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem pair_congruence_condition (v : option_int_type) (X : product_finite_type → ∀ α, ZMod (Q' α)) (A : product_finite_type → ∀ α, ZMod (Q α))
    (h_analytic_2 : uniform_random_variable (shifted_pair X A)) (α : Φ × Fin (r + 1)) :
    uniform_random_variable (fun o => add_int_to_zmod (A o) (apply_sieve_equidistribution v (lift (X o))) α) := by
  obtain ⟨-, hA, h_bounds_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_analytic_2
  have h_weight_drop : uniform_random_variable fun o => A o α := ((indep_pi_iff (E := fun α o => A o α)).1 hA).1 α
  have hi : Indep (fun o => A o α) X :=
    modular_update_probability.indep_of_measurable_right (Y := fun o => A o α) h_bounds_2.symm (fun ω ω' h => congrFun h α)
  exact (Indep.rel_update h_weight_drop hi fun x => Equiv.addRight (((apply_sieve_equidistribution v (lift x) α : ℤ)) : ZMod (Q α))).1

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

private theorem energy_bound_for_small_N {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {N : ℝ} (hN : N ≤ sc.T ^ (1 / 1000 : ℝ)) :
    N * sc.e ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have he := eval2_homogeneous_scaling_compatible_embedding_lifting.2.2
  have he0 := sc.chain_edge_lengths_positive
  rcases le_or_gt N 0 with valuation_bound_submodule_2 | valuation_bound_submodule_2
  · have : N * sc.e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg valuation_bound_submodule_2 he0.le
    exact this.trans (Real.rpow_nonneg valuation_subring_integral.le _)
  calc N * sc.e ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-20 : ℝ) := mul_le_mul hN he he0.le (by positivity)
    _ = sc.T ^ ((1 / 1000 : ℝ) + (-20)) := (Real.rpow_add valuation_subring_integral _ _).symm
    _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem main_distance_bound_core_map_bounds {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (Q α) (g α)) (nonvanishing_log_representation : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : product_finite_type → ∀ α, ZMod (Q' α)) (A : product_finite_type → ∀ α, ZMod (Q α)) (h_analytic_2 : uniform_random_variable (shifted_pair X A)) :
    sc.ω.weight_exception_sum_bound (sc.T ^ (-(1 / 2 : ℝ))) fun P =>
      dist (w.A.field_map P (lifted_mean_field v ρ₀ (weighted_smul_module_construction ρ₀ J) (shifted_pair X A)))
        (span_of_finset_pairwise Finset.univ (fun α => wt ρ₀ α •
            w.A.field_map P ((J α).Y fun o => add_int_to_zmod (A o) (apply_sieve_equidistribution v (lift (X o))) α)) ⊞₂
          matrix_patch (w.A.res P) (fun α o => A o α) (wt ρ₀)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  classical
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have he0 := sc.chain_edge_lengths_positive
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have hu_basis : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨-, hA, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_analytic_2
  obtain ⟨h_weight_drop, hAI⟩ := (indep_pi_iff (E := fun α o => A o α)).1 hA
  have hB := pair_congruence_condition v X A h_analytic_2
  have hwt : ∀ α : Φ × Fin (r + 1), (wt ρ₀ α : ℝ) ≤ sc.T := by
    intro α
    have h1 : ((r - (α.2 : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r _
    simp only [wt, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have t_plus_s1_ne : (10 : ℝ) ^ 10 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_ramification_tower : sc.e * sc.T ^ 20 ≤ 1 := by
    have h := eval2_homogeneous_scaling_compatible_embedding_lifting.2.2
    have h_pow_le_pow_48 : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 20
    rw [Real.rpow_neg valuation_subring_integral.le, h_pow_le_pow_48] at h
    calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h_one_le_t_pow_2 : sc.T * sc.e ≤ 1 := by
    have h := e_bounded_by_T_inverse analytic_approx he0 h_ramification_tower
    calc sc.T * sc.e ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_left h valuation_subring_integral.le
      _ = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  obtain ⟨h_tl_upper_bound, bound_result_2, h_cast_ne_zero, h_one_le_t_sq, he1⟩ := basic_inequalities_from_constraints analytic_approx h_ideal_gen_prop he0 h_ramification_tower
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans h_ideal_gen_prop
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.scale_bound
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) + 1 with card_def_x
  have hN1 : (1 : ℝ) ≤ N := by simp [card_def_x]; positivity
  have hN2 : (N : ℝ) ≤ 2 * sc.T := by
    have : (N : ℝ) = Fintype.card (Φ × Fin (r + 1)) + 1 := by simp [card_def_x]
    linarith
  set B := fun α : Φ × Fin (r + 1) => fun o => add_int_to_zmod (A o) (apply_sieve_equidistribution v (lift (X o))) α with b_def
  have hentry : lifted_mean_field v ρ₀ (weighted_smul_module_construction ρ₀ J) (shifted_pair X A) =
      (span_of_finset_pairwise Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂ matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α o => A o α) (wt ρ₀) := by
    rw [← convolution_weight_identity w.A.toadmissible_structure_entropy_decomposition_determinant ⟨2, by norm_num, by norm_num⟩ ρ₀ A hA]
    rfl
  have forall_alpha : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.approximation_sequence (wt ρ₀ α • (J α).Y (B α)) (sc.T * sc.G) (sc.T * sc.G) (sc.T * sc.e) := by
    intro α _
    refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono (w := w) (main_construction_data_additive_combinatorics_sieve.approximation_sequence.smul w ((J α).approx _ (hB α)) (wt ρ₀ α)) ?_ ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) (by linarith)
    · exact mul_le_mul_of_nonneg_right (hwt α) he0.le
  have term_flubvr : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), (wt ρ₀ α • (J α).Y (B α)).step_mean = 0 := by
    intro α _
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (J α).mean _ (hB α), mul_zero]
  obtain ⟨a_sq_le_j, h_in_restrict_support⟩ := w.approximate_linear_combination_bound Finset.univ (N := N) (by simp [card_def_x]) (by simp [card_def_x])
    (fun α => wt ρ₀ α • (J α).Y (B α)) (fun _ => 1) sc.ω (e₁ := sc.e) term_flubvr forall_alpha (fun _ _ => le_rfl)
    (by nlinarith) (mul_nonneg valuation_subring_integral.le (by linarith)) (mul_pos valuation_subring_integral he0) h_one_le_t_pow_2 he0 rfl
    (scaled_log_expression_bounded_by_lambda analytic_approx h_one_le_t_pow_2 h_tl_upper_bound bound_result_2 h_cast_ne_zero he0 (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) (t_plus_s1_ne.trans h_tl_upper_bound)) hN1
      (by linarith) wronskian_valuation_bounds_2 hΛ)
  have finset_univ_property : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      w.approximation_sequence (wt ρ₀ α • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => A o α)) (10 * sc.T ^ 6) (4000 * sc.T ^ 2)
        (sc.T * (sc.T ^ 3)⁻¹) := by
    intro α _
    have hH : H (fun o => A o α) ≤ sc.T ^ 2 := by
      refine (additive_combinatorics_sieve.entropy_upper_bound_log_card (h_weight_drop α).1).trans ?_
      rw [ZMod.card]
      nlinarith [nonvanishing_log_representation α]
    have implies_chain_step : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
    refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono (w := w) (main_construction_data_additive_combinatorics_sieve.approximation_sequence.smul w (local_field_predicate_bound w (h_weight_drop α).1 analytic_approx (by positivity) implies_chain_step hH)
      (wt ρ₀ α)) ?_ ?_ ?_
    · rw [div_inv_eq_mul]
      calc (wt ρ₀ α : ℝ) * (10 * sc.T ^ 2 * sc.T ^ 3) ≤ sc.T * (10 * sc.T ^ 2 * sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ = 10 * sc.T ^ 6 := by ring
    · calc (wt ρ₀ α : ℝ) * (2000 * (sc.T + 1)) ≤ sc.T * (2000 * (sc.T + 1)) :=
            mul_le_mul_of_nonneg_right (hwt α) (by positivity)
        _ ≤ 4000 * sc.T ^ 2 := by nlinarith
    · exact mul_le_mul_of_nonneg_right (hwt α) (by positivity)
  have step_mean_zero_21 : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))),
      (wt ρ₀ α • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => A o α)).step_mean = 0 := by
    intro α _
    have h0 : (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => A o α).step_mean = 0 := (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid (h_weight_drop α).1)).1
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, h0, mul_zero]
  obtain ⟨hPa, -⟩ := w.approximate_linear_combination_bound Finset.univ (N := N) (by simp [card_def_x]) (by simp [card_def_x])
    (fun α => wt ρ₀ α • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => A o α)) (fun _ => 1) sc.ω (e₁ := 1) step_mean_zero_21 finset_univ_property
    (fun _ _ => le_rfl) (by nlinarith [pow_le_pow_left₀ (by norm_num) analytic_approx 6]) (by positivity) (by positivity)
    (by rw [mul_inv_le_iff₀ (by positivity)]; nlinarith [one_le_pow₀ analytic_approx (n := 2)]) one_pos rfl
    (specialized_scaled_expression_bounded_by_lambda t_plus_s1_ne hN1 hN2 h_one_le_t_sq hΛ)
  simp only [one_smul] at a_sq_le_j h_in_restrict_support hPa
  have h_analytic_at_zero : w.approximation_sequence (matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α o => A o α) (wt ρ₀)) _ _ _ := hPa
  set S₁ : ℝ := N * (sc.T * sc.G + 2) with hS₁
  set S₂ : ℝ := N * (10 * sc.T ^ 6 + 2) with hS₂
  set index_type_sum_product : ℝ := 2 * S₁ + 2 * S₂ + 2 with h_exists_bound_2
  set L : ℝ := sc.G / sc.e with hL
  have h_s1_nonneg : 0 ≤ S₁ := mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have h_s2_pow6_nonneg : 0 ≤ S₂ := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hK : 0 < (L ^ 10)⁻¹ := inv_pos.2 (pow_pos (div_pos (by linarith) he0) 10)
  have h3 := w.dist_bound_modular_sum a_sq_le_j h_analytic_at_zero he0 (S := index_type_sum_product) (by linarith) (by linarith) hK sc.ω
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h_in_restrict_support h3
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω cubic_diophantine_bound_for_helper_fn ?_ ?_
  · exact ratio_bound_eight t_plus_s1_ne h_one_le_t_pow_2 h_ramification_tower h_tl_upper_bound h_one_le_t_sq bound_result_2 h_cast_ne_zero he0 hN1 hN2 wronskian_valuation_bounds_2 hΛ
  · intro P _ ⟨hPJ, h_theta⟩
    have aeval_homogeneous_scaling_span_integrality_transcendence : (span_of_finset_pairwise Finset.univ fun α => w.A.field_map P (wt ρ₀ α • (J α).Y (B α))) =
        span_of_finset_pairwise Finset.univ fun α => wt ρ₀ α • w.A.field_map P ((J α).Y (B α)) := by
      congr 1
      funext α
      exact matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul P _ _
    rw [aeval_homogeneous_scaling_span_integrality_transcendence] at hPJ
    have h_deriv_on_ratfunc : w.A.field_map P (matrix_patch w.A.toadmissible_structure_entropy_decomposition_determinant (fun α o => A o α) (wt ρ₀)) =
        matrix_patch (w.A.res P) (fun α o => A o α) (wt ρ₀) := prime_product_commutation w P hAI (fun α => (h_weight_drop α).1) (wt ρ₀)
    rw [h_deriv_on_ratfunc] at h_theta
    rw [hentry]
    refine (dist_triangle _ (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => wt ρ₀ α • (J α).Y (B α)) ⊞₂
      matrix_patch (w.A.res P) (fun α o => A o α) (wt ρ₀)) _).trans ?_
    refine (add_le_add h_theta ((op_lipschitz _ _ _ _).trans (add_le_add hPJ (le_of_eq (dist_self _))))).trans ?_
    exact bound_N_times_T_inv t_plus_s1_ne h_one_le_t_pow_2 h_ramification_tower he0 h_tl_upper_bound h_one_le_t_sq bound_result_2 h_cast_ne_zero hN1 hN2 wronskian_valuation_bounds_2

theorem exceptional_set_distance_bound {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (Q α) (g α)) (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : product_finite_type → ∀ α, ZMod (Q' α)) (A : product_finite_type → ∀ α, ZMod (Q α)) (h_analytic_2 : uniform_random_variable (shifted_pair X A)) :
    sc.ω.weight_exception_sum_bound (sc.T ^ (-(1 / 2 : ℝ))) fun P => ∀ α, ∀ E' : product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E' →
      probability_x (fun o => E' o ≠ slice_by_fixed_q _ (lift_vec_to_O fun o' => add_int_to_zmod (A o') (apply_sieve_equidistribution v (lift (X o'))) α) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
      dist (w.A.field_map P ((J α).Y fun o => add_int_to_zmod (A o) (apply_sieve_equidistribution v (lift (X o))) α)) (w.parallel_set P sc.n (g α) E') ≤
        3 / sc.T := by
  classical
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have inv_pos_bound : 0 < sc.T⁻¹ := by positivity
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ valuation_subring_integral]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ valuation_subring_integral.ne'
      have := sc.linear_log_cubic_bound
      rw [one_div] at this
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.tau_le_bound_2]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one inv_pos_bound.le (by rw [inv_le_one₀ valuation_subring_integral]; linarith) (by norm_num)
    have : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have h_diag : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.scaled_component_has P hP).2 _
  have hq : ∀ (q : ℕ) [NeZero q], 10 * sc.Y ^ sc.n ≤ sc.τ * q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ sc.τ := by
    intro q _ hq P hP
    have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [div_le_iff₀ zero_character_bounded_denominator]
    have := h_diag P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.scaled_component_has P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.log_bound_34
  have hN : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.ω.weight_exception_sum_bound sc.e fun P =>
      ∀ E' : product_finite_type → ZMod ((P : ℕ) ^ sc.n),
        exceptional_set_density_prop (3 * (sc.T ^ 4)⁻¹) E' (lift_vec_to_O fun o => add_int_to_zmod (A o) (apply_sieve_equidistribution v (lift (X o))) α) →
        dist (w.A.field_map P ((J α).Y fun o => add_int_to_zmod (A o) (apply_sieve_equidistribution v (lift (X o))) α)) (w.parallel_set P sc.n (g α) E') ≤
          sc.e + 4 * sqrt_three_tau_power_plus_tau_h (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T := by
    intro α _
    obtain ⟨J', hJ'⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.shift_error_bound w (J α).toapproximation_structure_field_sieve_construction (J α).iterative_join (J α).le_one hτ' hτ2
      (hq (Q α) (J α).hat) hh
    have h := J'.names _ (pair_congruence_condition v X A h_analytic_2 α)
    rw [hJ'] at h
    exact h
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_condition_finset_sum sc.ω Finset.univ (fun _ => sc.e) _ hN
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω cubic_diophantine_bound_for_helper_fn ?_ ?_
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact energy_bound_for_small_N eval2_homogeneous_scaling_compatible_embedding_lifting hnm
  · intro P _ hP α E' h_k_exists_2 hpr
    have h := hP α (Finset.mem_univ _) E' ⟨h_k_exists_2, hpr⟩
    have hk := inverse_bound_for_large_T hT
    have he1 : sc.e ≤ sc.T⁻¹ := by have := sc.linear_log_cubic_bound; rwa [one_div] at this
    rw [div_eq_mul_inv]
    linarith


end spectral_character_approximation.Pair

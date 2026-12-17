module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.transport_shift_bounds
public import Proofs.entropy_sqrt_inequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.distance_bounds_composed_maps

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem dist_bound_composed_y_map {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] {a₁ a₂ : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q₁ a₁)
    (J' : w.field_sieve_data sc q₂ a₂) (ha : ∀ m μ, a₁ m μ ≤ a₂ m μ) {X : product_finite_type → ZMod q₁} {Y' : product_finite_type → ZMod q₂}
    (hXY : uniform_random_variable (shifted_pair X Y')) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 8) (hq : (q₂ : ℝ) ≤ τ₀ * q₁) :
    dist (J.Y (shift_label X (lift_vec_to_O Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤
      24 * sc.e + 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
  obtain ⟨hX, hY, h_prob_indep⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  have hX' : uniform_random_variable (shift_label X (lift_vec_to_O Y')) :=
    (Indep.rel_update hX h_prob_indep fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q₁)).1
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have zero_character_bounded_denominator : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have h_res_eq_zero : (0 : ℝ) < q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₂)
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := sc.epsilon_le_one_over_hundred
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ 1 / 100 := (div_le_self he.le (by linarith)).trans he1
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
      _ ≤ (sc.e / sc.T) ^ 1 := pow_le_pow_of_le_one h0 (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by simpa using h1
  have h_tau_nonneg : 0 ≤ τ₀ := by
    by_contra hn
    push_neg at hn
    nlinarith only [hn, zero_character_bounded_denominator, h_res_eq_zero, hq]
  have rational_in_zmultiples_implies_zero : 0 ≤ entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.A.field_map P (J.Y (shift_label X (lift_vec_to_O Y'))) ⊞₂ w.A.field_map P (J'.Y Y'))
        (w.A.field_map P (J.Y X) ⊞₂ w.A.field_map P (J'.Y Y')) ≤ 4 * sc.e + 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names _ hX'
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
    have n₃ : sc.ω.weight_exception_sum_bound sc.e _ := J'.names Y' hY
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.linear_log_cubic_bound (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
    obtain ⟨E, h_field_reduction, h_idempotent, hE, h_winding_integral, hsum⟩ := field_reduction_pair hXY ((P : ℕ) ^ sc.n)
    obtain ⟨trunc_error_bound, h_prob_bound_11, h_eisenstein_data⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_idempotent
    obtain ⟨E'', h_inclusion_matrix⟩ := v_mod_p_reduction (m := ((P : ℕ) ^ sc.n)) hX'
    have integrality_iff_real_cast : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ zero_character_bounded_denominator]; push_cast; linarith only [h_find_spec, J.hat]
    have h_ratio_bound_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_res_eq_zero]; push_cast; linarith only [h_find_spec, J'.hat]
    have h_eq_q : (q₂ : ℝ) / q₁ ≤ τ₀ := by rw [div_le_iff₀ zero_character_bounded_denominator]; linarith
    have cover_by_balls : uniform_random_variable (fun ω => E ω + h_field_reduction ω) := (Indep.rel_update h_prob_bound_11 h_eisenstein_data.symm fun c => Equiv.addLeft c).1
    have d₁ := h₁ E'' ⟨h_inclusion_matrix.1, by linarith [h_inclusion_matrix.2]⟩
    have d₂ := h₂ E ⟨trunc_error_bound, by linarith⟩
    have d₃ := h₃ h_field_reduction ⟨h_prob_bound_11, by linarith⟩
    have hcone : w.parallel_set P sc.n a₁ (fun ω => E ω + h_field_reduction ω) ⊞₂ w.parallel_set P sc.n a₂ h_field_reduction =
        w.parallel_set P sc.n a₁ E ⊞₂ w.parallel_set P sc.n a₂ h_field_reduction := by
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      rw [← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      have := additive_combinatorics_sieve.Cone.cone_shift_invariance_cone_evaluation_decomposition (w.sys P h7) J.iterative_join J'.iterative_join 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_idempotent
      simpa using this
    have hp : probability_x (fun ω => E'' ω - (E ω + h_field_reduction ω) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have : probability_x (fun ω => E'' ω - (E ω + h_field_reduction ω) ≠ 0) ≤
          probability_x (fun ω => E'' ω ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O (shift_label X (lift_vec_to_O Y'))) ω) +
            probability_x (fun ω => E ω + h_field_reduction ω ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O (shift_label X (lift_vec_to_O Y'))) ω) :=
        modular_update_probability.measure_subadditivity_union (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [h_inclusion_matrix.2]
    have h_log_decomposition : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have log_witness_bound : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_diag
      have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.log_bound_34, mul_le_mul_of_nonneg_left log_witness_bound quadratic_form_real_part_nonnegativity]
    have log_nonneg_4 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + h_field_reduction ω)) ≤
        Real.binEntropy (probability_x fun ω => E'' ω - (E ω + h_field_reduction ω) ≠ 0) +
          (probability_x fun ω => E'' ω - (E ω + h_field_reduction ω) ≠ 0) * Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      entropy_bound_by_cardinality (modular_update_probability.loc_pair_fst_snd h_inclusion_matrix.1.1 cover_by_balls.1 (fun a b => a - b)) 0
    have hp0 := modular_update_probability.nonneg_modular_update_probability (fun ω => E'' ω - (E ω + h_field_reduction ω) ≠ 0)
    have h_binomial_expansion : Real.binEntropy (probability_x fun ω => E'' ω - (E ω + h_field_reduction ω) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp h_log_decomposition log_nonneg_4 (by linarith)
    have infimum_related_value : dist (w.parallel_set P sc.n a₁ E'') (w.parallel_set P sc.n a₁ (fun ω => E ω + h_field_reduction ω)) ≤
        4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      rw [(w.core P).core_map_is_isometry.dist_eq]
      refine le_trans (additive_combinatorics_sieve.Cone.cone_lipschitz_bound (w.sys P h7) J.iterative_join (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_inclusion_matrix.1 cover_by_balls) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    calc dist (w.A.field_map P (J.Y (shift_label X (lift_vec_to_O Y'))) ⊞₂ w.A.field_map P (J'.Y Y'))
          (w.A.field_map P (J.Y X) ⊞₂ w.A.field_map P (J'.Y Y'))
        ≤ dist (w.A.field_map P (J.Y (shift_label X (lift_vec_to_O Y'))) ⊞₂ w.A.field_map P (J'.Y Y'))
            (w.parallel_set P sc.n a₁ E'' ⊞₂ w.parallel_set P sc.n a₂ h_field_reduction) +
          dist (w.parallel_set P sc.n a₁ E'' ⊞₂ w.parallel_set P sc.n a₂ h_field_reduction)
            (w.parallel_set P sc.n a₁ (fun ω => E ω + h_field_reduction ω) ⊞₂ w.parallel_set P sc.n a₂ h_field_reduction) +
          dist (w.parallel_set P sc.n a₁ (fun ω => E ω + h_field_reduction ω) ⊞₂ w.parallel_set P sc.n a₂ h_field_reduction)
            (w.A.field_map P (J.Y X) ⊞₂ w.A.field_map P (J'.Y Y')) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + sc.e) + (4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + sc.e) := by
          refine add_le_add (add_le_add (le_trans (op_lipschitz _ _ _ _) (add_le_add d₁ d₃))
            (le_trans (op_lipschitz _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add infimum_related_value le_rfl
          · rw [hcone]
            refine le_trans (op_lipschitz _ _ _ _) ?_
            rw [dist_comm (w.parallel_set P sc.n a₁ E), dist_comm (w.parallel_set P sc.n a₂ h_field_reduction)]
            exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have one_lt_e : sc.e ≤ 1 := by linarith
  have const_fn_bound : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [one_lt_e, hG, he]
  have key := w.approx_homomorphism_lipschitz_transfer sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) h_ae_nonsingular
  linarith

theorem error_term_bounded_by_100_over_T {T e τ : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he1 : e ≤ 1 / T) (g_nonzero_tau : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) : 24 * e + 4 * entropy_growth_bound (2 * ((T ^ 4)⁻¹ / 2) + 2 * τ) T ≤ 100 / T := by
  have valuation_subring_integral : 0 < T := by linarith
  have hu0 : 0 < T⁻¹ := inv_pos.2 valuation_subring_integral
  have hu_basis : T⁻¹ * T = 1 := inv_mul_cancel₀ valuation_subring_integral.ne'
  have hu1 : T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  have he : e ≤ T⁻¹ := by rw [inv_eq_one_div]; exact he1
  have h4 : (T ^ 4)⁻¹ = T⁻¹ ^ 4 := by rw [inv_pow]
  have h_ramification_tower : e / T = e * T⁻¹ := div_eq_mul_inv e T
  rw [h_ramification_tower] at hτ
  rw [h4, div_eq_mul_inv 100 T]
  have hτ' : τ ≤ T⁻¹ ^ 8 :=
    calc τ ≤ (e * T⁻¹) ^ 4 := hτ
      _ ≤ (T⁻¹ * T⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right he hu0.le) 4
      _ = T⁻¹ ^ 8 := by ring
  have eta_in_interval : T⁻¹ ^ 4 ≤ 1 / 100 := by
    have : T⁻¹ ^ 4 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have hu2 : 2 * T⁻¹ ^ 2 ≤ 1 := by
    have : T⁻¹ ^ 2 ≤ T⁻¹ := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
    linarith
  have h_valuation_sum_2 : T⁻¹ ^ 8 = T⁻¹ ^ 4 * T⁻¹ ^ 4 := by ring
  have h_minkowski : 0 ≤ T⁻¹ ^ 4 := by positivity
  have hx0 : 0 ≤ 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := by positivity
  have hx1 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 2 * T⁻¹ ^ 4 := by nlinarith only [hτ', h_valuation_sum_2, eta_in_interval, h_minkowski]
  have hx12 : 2 * (T⁻¹ ^ 4 / 2) + 2 * τ ≤ 1 / 2 := by nlinarith only [hx1, eta_in_interval]
  have h_prod_ne_zero : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ≤ √(2 * (T⁻¹ ^ 4 / 2) + 2 * τ) := by
    refine (Real.le_sqrt (by positivity) hx0).2 ?_
    have t_power_bound : (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 1 := by
      calc (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2 ≤ 2 * T⁻¹ ^ 4 * T ^ 2 :=
            mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = 2 * T⁻¹ ^ 2 * (T⁻¹ * T) ^ 2 := by ring
        _ ≤ 1 := by rw [hu_basis, one_pow, mul_one]; exact hu2
    calc ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T) ^ 2
        = (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * ((2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * T ^ 2) := by ring
      _ ≤ (2 * (T⁻¹ ^ 4 / 2) + 2 * τ) * 1 := mul_le_mul_of_nonneg_left t_power_bound hx0
      _ = 2 * (T⁻¹ ^ 4 / 2) + 2 * τ := mul_one _
  have hf := entropy_linear_bound_under_constraints hx0 hu0.le hx12 hx1 h_prod_ne_zero
  linarith

theorem dist_bound_triple_composed_map (h_sum_le_tower : ∀ m μ, a m μ ≤ g m μ) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (hT : sieve_condition sc) (h_approximation_conditions_2 : w.field_sieve_data sc Q' a) (analytic_tangent_kernel_series : w.field_sieve_data sc Q g) {W : product_finite_type → ZMod Q'}
    {B : product_finite_type → ZMod Q} {X : product_finite_type → ZMod q} (proper_analytic_action_15 : uniform_random_variable fun o => (W o, (B o, X o))) :
    dist (h_approximation_conditions_2.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ analytic_tangent_kernel_series.Y B)
      (h_approximation_conditions_2.Y (fun o => W o + ((X o).val : ZMod Q')) ⊞₂ analytic_tangent_kernel_series.Y B) ≤ 100 / sc.T := by
  have analytic_approx : 100 ≤ sc.T := sc.sc_T_lower_bound
  have hp : uniform_random_variable (shifted_pair W (shifted_pair B X)) := proper_analytic_action_15
  obtain ⟨hW, hBX, h_surj_4⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hp
  have hs := Indep.rel_update hW h_surj_4 fun r : ZMod Q × ZMod q => Equiv.addRight ((r.2.val : ZMod Q'))
  have hA : uniform_random_variable fun o => W o + ((X o).val : ZMod Q') := hs.1
  have coeff_is_algebraic : Indep (fun o => W o + ((X o).val : ZMod Q')) B :=
    modular_update_probability.indep_of_measurable_left (Y := B) hs.2 (fun ω ω' h => congrArg Prod.fst h)
  have hAB : uniform_random_variable (shifted_pair (fun o => W o + ((X o).val : ZMod Q')) B) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, (indep_pair_iff_probabilistic_independence_bounds_3.1 hBX).1, coeff_is_algebraic⟩
  have cumulative_implication : 0 < sc.T ^ 4 := by positivity
  have h_tau0_nonneg : (sc.T ^ 4)⁻¹ / 2 ≤ 1 / 8 := by
    have h_dim_formula_bound : 4 ≤ sc.T ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num) : sc.T ≤ sc.T ^ 4)
    have : (sc.T ^ 4)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h_dim_formula_bound
    linarith
  have hq : (Q : ℝ) ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := by
    have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have valuation_power_ratio_2 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have eval_sum_result : (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) = Q * sc.T ^ 6 / 2 := by
      field_simp
    calc (Q : ℝ) ≤ Q * sc.T ^ 6 / 2 := by nlinarith only [h_log_height_nonneg_2, valuation_power_ratio_2, analytic_approx]
      _ = (sc.T ^ 4)⁻¹ / 2 * ((Q : ℝ) * sc.T ^ 10) := eval_sum_result.symm
      _ ≤ (sc.T ^ 4)⁻¹ / 2 * Q' := mul_le_mul_of_nonneg_left hQ' (by positivity)
  have key := dist_bound_composed_y_map h_approximation_conditions_2 analytic_tangent_kernel_series h_sum_le_tower hAB h_tau0_nonneg hq
  have h_approx_cond_14 : shift_label (fun o => W o + ((X o).val : ZMod Q')) (lift_vec_to_O B) =
      fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    funext o
    simp only [shift_label, lift_vec_to_O, Int.cast_natCast]
  rw [h_approx_cond_14] at key
  exact key.trans (error_term_bounded_by_100_over_T analytic_approx sc.chain_edge_lengths_positive.le sc.linear_log_cubic_bound sc.tau_positive_2.le sc.tau_le_bound_2)

end spectral_character_approximation.zmod_equidistribution_main.distance_bounds_composed_maps

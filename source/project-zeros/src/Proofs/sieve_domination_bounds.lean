module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.entropy_mutual_info_bounds
public import Proofs.transport_shift_bounds
public import Proofs.error_amplification_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.pointwise_domination_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem lower_bound_on_pointwise_domination_bounds (hT : sieve_condition sc) : 32 / sc.T ≤ sieve_decay_power sc 1 := by
  have h_finrank_bound_4 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_finrank_bound_4
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos h_t_pos_2 _
  have h_eval_ne_zero_2 : u ≠ 0 := hu0.ne'
  have h_mem_filter : sc.T = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]; norm_num
  have h_sum_bound_3 : sieve_decay_power sc 1 = u⁻¹ := by
    unfold sieve_decay_power; rw [pow_one, Real.rpow_neg h_t_pos_2.le, ← hu]
  have coeff_zero_prod_2 : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 3 < 10 ^ 3 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [h_mem_filter] at h_finrank_bound_4
    exact (not_le.2 hlt) h_finrank_bound_4
  rw [h_sum_bound_3, h_mem_filter, div_le_iff₀ (by positivity)]
  have h3 : u⁻¹ * u ^ 3 = u ^ 2 := by field_simp
  rw [h3]
  nlinarith

theorem bin_entropy_plus_pi_L_bound {π L x : ℝ} (h0 : 0 ≤ π) (hx : 0 < x) (hx1 : x ≤ 1 / 100) (hπ : π ≤ x ^ 4)
    (hL : π * L ≤ x ^ 2) : Real.binEntropy π + π * L ≤ (2 * x) ^ 2 := by
  have h_x_le_shift : x ^ 4 ≤ 1 := pow_le_one₀ hx.le (by linarith)
  have hb := binomial_entropy_power_bound h0 (by linarith)
  have hr : π ^ ((3 : ℝ) / 4) ≤ x ^ 3 := by
    calc π ^ ((3 : ℝ) / 4) ≤ (x ^ 4) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hπ (by norm_num)
      _ = x ^ 3 := by rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx.le]; norm_num
  have hx3 : x ^ 3 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : x ≤ 1) (sq_nonneg x)
    nlinarith
  nlinarith

theorem dist_bound_under_pointwise_domination (hT : sieve_condition sc) {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc q a) (J' : w.field_sieve_data sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : product_finite_type → ZMod q}
    {Y' : product_finite_type → ZMod q'} (hXY : uniform_random_variable (shifted_pair X Y')) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) :
    dist (J.Y (shift_label X (lift_vec_to_O Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ sieve_decay_power sc 1 := by
  obtain ⟨hX, hY, h_prob_indep⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  have hX' : uniform_random_variable (shift_label X (lift_vec_to_O Y')) :=
    (Indep.rel_update hX h_prob_indep fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have h_finrank_bound_4 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := sc.epsilon_le_one_over_hundred
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_res_eq_zero : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have cumulative_implication : (0 : ℝ) < sc.T ^ 4 := by positivity
  have h_eq_q : (q' : ℝ) / q ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ zero_character_bounded_denominator, inv_mul_eq_div, le_div_iff₀ cumulative_implication]; exact hq
  have h_tau_bound_11 : sc.τ ≤ (sc.T ^ 4)⁻¹ := by
    have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.tau_le_bound_2
    have h2 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := h1
      _ ≤ 1 / sc.T ^ 4 := by gcongr
      _ = (sc.T ^ 4)⁻¹ := one_div _
  have sigma_zero_result : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 cumulative_implication.le
  obtain ⟨τ₀, h_tau0_nonneg⟩ : ∃ τ₀ : ℝ, τ₀ = sc.τ / 10 + (sc.τ / 10 + sc.τ / 10 + (sc.T ^ 4)⁻¹) := ⟨_, rfl⟩
  have h_tau_nonneg : 0 ≤ τ₀ := by rw [h_tau0_nonneg]; positivity
  have h_tau_bound_3 : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹ := by rw [h_tau0_nonneg]; linarith
  have h_reindex_eq : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (le_trans h_sc_lower_bound (le_self_pow₀ (by linarith) (by norm_num)))
  have tau_le_half : τ₀ ≤ 1 / 2 := by linarith
  have third_component_4 : entropy_growth_bound τ₀ sc.T ≤ 4 / sc.T := by
    have hx : (0 : ℝ) < 2 / sc.T := by positivity
    have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h_x_le_shift : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
    have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
      have := mul_le_mul_of_nonneg_right h_tau_bound_3 cumulative_implication.le
      rwa [mul_assoc, inv_mul_cancel₀ cumulative_implication.ne', mul_one] at this
    have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) h_tau_nonneg
      have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
      rw [e1]; linarith
    have hb := bin_entropy_plus_pi_L_bound h_tau_nonneg hx hx1 (by rw [h_x_le_shift]; linarith) hL
    unfold entropy_growth_bound
    rw [show 4 / sc.T = √((2 * (2 / sc.T)) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
    exact Real.sqrt_le_sqrt hb
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.A.field_map P (J.Y (shift_label X (lift_vec_to_O Y'))) ⊞₂ w.A.field_map P (J'.Y Y'))
        (w.A.field_map P (J.Y X) ⊞₂ w.A.field_map P (J'.Y Y')) ≤ 4 * sc.e + 4 * entropy_growth_bound τ₀ sc.T := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names _ hX'
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
    have n₃ : sc.ω.weight_exception_sum_bound sc.e _ := J'.names Y' hY
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω n₁ n₂) n₃)
      (by linarith) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_remaining_assumption : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_diag) (Nat.cast_nonneg _)).trans sc.log_bound_34
    obtain ⟨E, h_field_reduction, h_idempotent, hE, h_winding_integral, hsum⟩ := field_reduction_pair hXY ((P : ℕ) ^ sc.n)
    obtain ⟨trunc_error_bound, h_prob_bound_11, h_eisenstein_data⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_idempotent
    have integrality_iff_real_cast : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ zero_character_bounded_denominator]; push_cast; linarith only [h_find_spec, J.hat]
    have h_ratio_bound_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_res_eq_zero]; push_cast; linarith only [h_find_spec, J'.hat]
    have h_proper_action_8 : uniform_random_variable fun ω => E ω + h_field_reduction ω := (Indep.rel_update h_prob_bound_11 h_eisenstein_data.symm fun c => Equiv.addLeft c).1
    obtain ⟨E₁, h_approx_condition⟩ := J.extension_existence_modulus w hX' P hP
    have hpr := exceptional_set_density_prop.disagreement_bound_field_sieve_construction h_approx_condition (⟨h_proper_action_8, hsum⟩ : exceptional_set_density_prop _ (fun ω => E ω + h_field_reduction ω) (lift_vec_to_O (shift_label X (lift_vec_to_O Y'))))
    have hc := w.dist_bound_nearby_mod_p P J.iterative_join J.le_one h_approx_condition.unit_interval_measure h_proper_action_8 (τ₀ := τ₀)
      (hpr.trans (by rw [h_tau0_nonneg]; linarith)) tau_le_half h_remaining_assumption
    have d₁ := h₁ E₁ (exceptional_set_density_prop.mono h_approx_condition (by linarith))
    have d₂ := h₂ E ⟨trunc_error_bound, by linarith⟩
    have d₃ := h₃ h_field_reduction ⟨h_prob_bound_11, by linarith⟩
    have hcone : w.parallel_set P sc.n a (fun ω => E ω + h_field_reduction ω) ⊞₂ w.parallel_set P sc.n a' h_field_reduction =
        w.parallel_set P sc.n a E ⊞₂ w.parallel_set P sc.n a' h_field_reduction := by
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      rw [← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      have := additive_combinatorics_sieve.Cone.cone_shift_invariance_cone_evaluation_decomposition (w.sys P h7) J.iterative_join J'.iterative_join 0 (fun m μ _ => by simpa using ha m μ) 1 1 h_idempotent
      simpa using this
    have d₁' : dist (w.A.field_map P (J.Y (shift_label X (lift_vec_to_O Y')))) (w.parallel_set P sc.n a fun ω => E ω + h_field_reduction ω) ≤
        sc.e + 4 * entropy_growth_bound τ₀ sc.T := (dist_triangle _ _ _).trans (add_le_add d₁ hc)
    calc dist (w.A.field_map P (J.Y (shift_label X (lift_vec_to_O Y'))) ⊞₂ w.A.field_map P (J'.Y Y'))
          (w.A.field_map P (J.Y X) ⊞₂ w.A.field_map P (J'.Y Y'))
        ≤ dist (w.A.field_map P (J.Y (shift_label X (lift_vec_to_O Y'))) ⊞₂ w.A.field_map P (J'.Y Y'))
            (w.parallel_set P sc.n a (fun ω => E ω + h_field_reduction ω) ⊞₂ w.parallel_set P sc.n a' h_field_reduction) +
          dist (w.parallel_set P sc.n a (fun ω => E ω + h_field_reduction ω) ⊞₂ w.parallel_set P sc.n a' h_field_reduction)
            (w.A.field_map P (J.Y X) ⊞₂ w.A.field_map P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ ((sc.e + 4 * entropy_growth_bound τ₀ sc.T) + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (op_lipschitz _ _ _ _) (add_le_add d₁' d₃)) ?_
          rw [hcone]
          refine le_trans (op_lipschitz _ _ _ _) ?_
          rw [dist_comm (w.parallel_set P sc.n a E), dist_comm (w.parallel_set P sc.n a' h_field_reduction)]
          exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * entropy_growth_bound τ₀ sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have one_lt_e : sc.e ≤ 1 := by linarith
  have const_fn_bound : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [one_lt_e, hG, he]
  have key := w.approx_homomorphism_lipschitz_transfer sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) h_ae_nonsingular
  have h32 := lower_bound_on_pointwise_domination_bounds hT
  have tail_sum_lower_bound := auxiliary_scalar_inequalities.T_e_product_bound_by_auxiliary hT
  have h_one_le_t_pow_2 : 48 * sc.e ≤ 1000 * sc.T * sc.e := by nlinarith
  have pow_k_eq_16 : 16 / sc.T = (32 / sc.T) / 2 := by ring
  have h_mi_bound : 4 * entropy_growth_bound τ₀ sc.T ≤ 16 / sc.T := by
    have : 4 * (4 / sc.T) = 16 / sc.T := by ring
    linarith
  linarith

theorem le_relation_from_dominated_sequences {a b : ℕ → ℝ → ℝ≥0} (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q]
    [NeZero Q'] (J : w.field_sieve_data sc Q a) (J' : w.field_sieve_data sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : sieve_condition sc) :
    Le (zmod_add_from_other_mod Q Q') J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction J'.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (sieve_decay_power sc 1) := by
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X h_mul_le_16 => ?_⟩
  have h_approx_cond_14 : (fun o => zmod_add_from_other_mod Q Q' (A o) (X o)) = shift_label A (lift_vec_to_O X) := by
    funext o; simp [zmod_add_from_other_mod, shift_label, lift_vec_to_O]
  show dist (J.Y A ⊞₂ J'.Y X) (J.Y (fun o => zmod_add_from_other_mod Q Q' (A o) (X o)) ⊞₂ J'.Y X) ≤ sieve_decay_power sc 1
  rw [h_approx_cond_14, dist_comm]
  exact dist_bound_under_pointwise_domination hT J J' hab h_mul_le_16 hQ

end spectral_character_approximation.zmod_equidistribution_main.pointwise_domination_bounds

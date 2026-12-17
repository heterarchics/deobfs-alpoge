module

public import Proofs.sieve_weighted_bounds
public import Proofs.weighted_sum_truncation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.sieve_support_properties

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem filter_at_infinity :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      is_admissible_packing tendsto_to_zero_transverse_tendsto.w R.sc' tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q ∧ is_admissible_packing tendsto_to_zero_transverse_tendsto.w R.sc' tendsto_to_zero_transverse_tendsto.log_sq_ceiling R.q' ∧
      (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * R.q' ≤ R.sc'.τ * tendsto_to_zero_transverse_tendsto.q / 32 := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun threshold_n _ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  have hB' : 0 ≤ max B 0 := le_max_right _ _
  have h_membership_2 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  refine ⟨(128 * max B 0 + Real.log (Q : ℝ) + 2) ^ 4 + 8, fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩
  have hS0 : 2 ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2 := by linarith
  have h_x_le_pow8 : (8 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2) 4]
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx0 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
  obtain ⟨s, hs0, h_matroid_closure_2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = tendsto_to_zero_transverse_tendsto.x := ⟨√(√tendsto_to_zero_transverse_tendsto.x), Real.sqrt_nonneg _, by
    calc √(√tendsto_to_zero_transverse_tendsto.x) ^ 4 = (√(√tendsto_to_zero_transverse_tendsto.x) ^ 2) ^ 2 := by ring
      _ = tendsto_to_zero_transverse_tendsto.x := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx0.le]⟩
  have hsS : 128 * max B 0 + Real.log (Q : ℝ) + 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt hs0 (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have spos : 0 < s := by linarith
  have log_nonneg_21 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_nonneg hx1
  have nonvanishing_log_representation : Real.log tendsto_to_zero_transverse_tendsto.x ≤ 4 * s := by
    have h1 : Real.log tendsto_to_zero_transverse_tendsto.x = 4 * Real.log s := by rw [← h_matroid_closure_2, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos spos
    linarith
  have hc1 : 1 ≤ c := le_trans R.c_h_lower_bound R.ch_le_c
  have hT : (100 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T := tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound
  have h_continuous_3 : tendsto_to_zero_transverse_tendsto.sc.T ≤ tendsto_to_zero_transverse_tendsto.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hh : tendsto_to_zero_transverse_tendsto.sc.T ≤ tendsto_to_zero_transverse_tendsto.h := le_trans h_continuous_3 tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_mem_t : tendsto_to_zero_transverse_tendsto.h ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_closure_le : tendsto_to_zero_transverse_tendsto.h ≤ tendsto_to_zero_transverse_tendsto.sc.lo :=
    le_trans h_mem_t (le_trans (le_self_pow₀ (by nlinarith) (by omega)) tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.lower_endpoint_bound)
  have h_lo_le_one : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.lo := by linarith
  have h_lo_bounded : tendsto_to_zero_transverse_tendsto.sc.lo ≤ tendsto_to_zero_transverse_tendsto.sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := R.sc'.ω.S) (f := R.sc'.ω.w)
      (by rw [R.sc'.ω.gaussian_sum_one_dim_bound]; norm_num)
    have hw := R.sc'.scaled_component_has P hP
    rw [R.h_lo_eq, R.Y'_eq] at hw
    linarith [hw.1, hw.2]
  have h_r_bound_le_qy : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.Y := by linarith
  have log_height_nonneg : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.sc.Y := by linarith
  have h_log_nonneg_18 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.sc.Y := Real.log_nonneg h_r_bound_le_qy
  have h_extra_bound_2 : Real.log tendsto_to_zero_transverse_tendsto.sc.Y ≤ max B 0 * (4 * s) := by
    have h1 := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.log_y_bound_4
    have h2 : B * Real.log tendsto_to_zero_transverse_tendsto.x ≤ max B 0 * Real.log tendsto_to_zero_transverse_tendsto.x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) log_nonneg_21
    have h3 : max B 0 * Real.log tendsto_to_zero_transverse_tendsto.x ≤ max B 0 * (4 * s) := mul_le_mul_of_nonneg_left nonvanishing_log_representation hB'
    linarith
  have h_pow_ineq_5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.q_lower_bound_2
  have pos_power_term : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.q := by exact_mod_cast Nat.pos_of_ne_zero tendsto_to_zero_transverse_tendsto.q_ne_zero_2.out
  have h_norm_bound_52 : Real.exp (tendsto_to_zero_transverse_tendsto.x ^ 2) ≤ tendsto_to_zero_transverse_tendsto.q := by
    have := Real.exp_le_exp.mpr tendsto_to_zero_transverse_tendsto.x_sq_log_bound
    rwa [Real.exp_log pos_power_term] at this
  have integrality_iff_real_cast : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 + 1 := by
    unfold sieve_data_spectral_character_approximation.log_sq_ceiling
    exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have v_le_bound_expr : (Q : ℝ) * tendsto_to_zero_transverse_tendsto.sc.Y ^ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling + 4) ≤ tendsto_to_zero_transverse_tendsto.q := by
    refine le_trans ?_ h_norm_bound_52
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hMr : ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling + 4 : ℕ) : ℝ) ≤ s ^ 4 * (4 * s) ^ 2 + 5 := by
      have linear_le_tower : Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ log_nonneg_21 nonvanishing_log_representation 2
      have := mul_le_mul_of_nonneg_left linear_le_tower hx0.le
      push_cast
      rw [h_matroid_closure_2]
      linarith
    have H_product_rule := mul_le_mul hMr h_extra_bound_2 h_log_nonneg_18 (by positivity)
    have hx2 : tendsto_to_zero_transverse_tendsto.x ^ 2 = s ^ 8 := by rw [← h_matroid_closure_2]; ring
    have e1 : s ^ 7 * (128 * max B 0 + Real.log (Q : ℝ) + 2) ≤ s ^ 7 * s :=
      mul_le_mul_of_nonneg_left hsS (by positivity)
    have hs1 : 1 ≤ s := by linarith
    have h7 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
    have e2 : max B 0 * s ≤ max B 0 * s ^ 7 := mul_le_mul_of_nonneg_left h7 hB'
    have eval_rename_sum_inr_eq_aeval_map : Real.log (Q : ℝ) * 1 ≤ Real.log (Q : ℝ) * s ^ 7 :=
      mul_le_mul_of_nonneg_left (by linarith) h_membership_2
    have hP : Real.log (Q : ℝ) + (s ^ 4 * (4 * s) ^ 2 + 5) * (max B 0 * (4 * s)) ≤ s ^ 8 := by
      nlinarith [mul_nonneg hB' hs0, pow_nonneg hs0 7]
    linarith
  have q_prime_eq : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n := by simp [full_sieve_construction.q']
  have h_q_prime_pos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have h_one_le_lo_cubed : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := one_le_pow₀ h_lo_le_one
  have approximation_bound_4 : (R.q' : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 ≤ tendsto_to_zero_transverse_tendsto.q := by rw [q_prime_eq]; exact R.q_bound
  have q_norm_bound_2 : (R.q' : ℝ) ≤ tendsto_to_zero_transverse_tendsto.q := by nlinarith
  have hd : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by
    have hdc : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only := tendsto_to_zero_transverse_tendsto.w.entropy_admissible.norm_le_total_norm
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.bound_le_S
    have rank_subset_le : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 tendsto_to_zero_transverse_tendsto.w.supported_by_K_only with h1 | h1
    · have : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card tendsto_to_zero_transverse_tendsto.w.D := Nat.cast_nonneg _
  have x_pow_four_le : tendsto_to_zero_transverse_tendsto.x ^ 4 ≤ (R.q₀ : ℝ) := by
    have hE : (4 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith [R.a_nonneg]) (Nat.cast_nonneg _)
      linarith [R.a_nonneg]
    calc tendsto_to_zero_transverse_tendsto.x ^ 4 = tendsto_to_zero_transverse_tendsto.x ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast hE)
      _ ≤ R.q₀ := R.analytic_closure_bound
  have jac_det_field : (1 : ℝ) ≤ R.Z := by linarith [R.lower_bound_z]
  have h_q0_le_z : (R.q₀ : ℝ) ≤ R.Z := by
    have zero_character_bounded_denominator : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ zero_character_bounded_denominator (by omega)
    have hxp : 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
      Real.one_le_rpow hx1 (by linarith [R.a_nonneg])
    have := R.z_upper_bound
    nlinarith [mul_le_mul_of_nonneg_left hxp (by linarith : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)))]
  have h_case : 1 ≤ scalar_multiple_of_set_sequence := by
    by_contra h0
    have k_nonneg : scalar_multiple_of_set_sequence = 0 := by omega
    have := R.sc'.sc_T_lower_bound
    have key : ∀ n : ℕ, n = 0 → R.Z ^ n = 1 := fun n hn => by rw [hn, pow_zero]
    rw [R.t_eq_z_pow, key scalar_multiple_of_set_sequence k_nonneg] at this
    norm_num at this
  have hZT : R.Z ≤ R.sc'.T := by rw [R.t_eq_z_pow]; exact le_self_pow₀ jac_det_field (by omega)
  have h_unit_decomposition : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.q ≤ R.sc'.T := by
    have hl := tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds
    have h_log_pos_6 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.q := le_trans (sq_nonneg _) tendsto_to_zero_transverse_tendsto.x_sq_log_bound
    have h1 : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.q ≤ tendsto_to_zero_transverse_tendsto.x * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) :=
      mul_le_mul hd hl h_log_pos_6 hx0.le
    have h2 : tendsto_to_zero_transverse_tendsto.x * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) ≤ tendsto_to_zero_transverse_tendsto.x ^ 4 :=
      calc tendsto_to_zero_transverse_tendsto.x * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) = 2 * tendsto_to_zero_transverse_tendsto.x ^ 3 := by ring
        _ ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ 3 := mul_le_mul_of_nonneg_right   (by linarith) (by positivity)
        _ = tendsto_to_zero_transverse_tendsto.x ^ 4 := by ring
    linarith
  have eval_option_bound : tendsto_to_zero_transverse_tendsto.sc.Y ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.sc.lo ^ 4 ≤ tendsto_to_zero_transverse_tendsto.sc.Y ^ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling + 4) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h_lo_bounded 4) (by positivity)
  have y_pow_m_ge_one : tendsto_to_zero_transverse_tendsto.sc.Y ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.sc.lo ≤ tendsto_to_zero_transverse_tendsto.sc.Y ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.sc.lo ^ 4 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ h_lo_le_one (by norm_num)) (by positivity)
  have h_commute_2 : tendsto_to_zero_transverse_tendsto.sc.Y ^ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling + 4) ≤ (Q : ℝ) * tendsto_to_zero_transverse_tendsto.sc.Y ^ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling + 4) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have prod_f_nonzero : (Q : ℝ) * (tendsto_to_zero_transverse_tendsto.sc.Y ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.sc.lo ^ 4) ≤ tendsto_to_zero_transverse_tendsto.q :=
    le_trans (mul_le_mul_of_nonneg_left eval_option_bound (by linarith)) v_le_bound_expr
  unfold is_admissible_packing
  rw [R.Y'_eq, R.h_lo_eq]
  refine ⟨⟨by linarith, h_unit_decomposition⟩, ⟨?_, ?_⟩, ?_⟩
  ·
    have hmax := R.h_q_bound
    have h_mem_3 : (tendsto_to_zero_transverse_tendsto.q : ℝ) < R.q' * ((Q : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3) := by
      rw [q_prime_eq]; calc (tendsto_to_zero_transverse_tendsto.q : ℝ) < (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := hmax
        _ = _ := by ring
    have hlhs : tendsto_to_zero_transverse_tendsto.sc.Y ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.sc.lo * ((Q : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3) ≤ tendsto_to_zero_transverse_tendsto.q := by
      have : tendsto_to_zero_transverse_tendsto.sc.Y ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.sc.lo * ((Q : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3) =
          (Q : ℝ) * (tendsto_to_zero_transverse_tendsto.sc.Y ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.sc.lo ^ 4) := by ring
      rw [this]
      exact prod_f_nonzero
    exact (lt_of_mul_lt_mul_right (lt_of_le_of_lt hlhs h_mem_3) (by positivity)).le
  · have := Real.log_le_log h_q_prime_pos q_norm_bound_2
    have hl : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.q :=
      mul_le_mul_of_nonneg_left this moller_character_formula
    linarith
  ·
    have sieve_card_bound := R.full_approx_field_sieve
    have witt_map_poly_in_submodule : R.params_x.β⁻¹ ≤ R.sc'.τ := sieve_card_bound.1.1.2
    have h_q0_norm_pos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.q0_prime.pos
    have h_exponent_pos : 0 < R.params_x.β := by
      refine lt_of_lt_of_le ?_ R.beta_bound_2
      have : 0 < tendsto_to_zero_transverse_tendsto.h := by linarith
      positivity
    have h_deform_prop := R.beta_upper_bound
    have h32 : 32 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ (R.q₀ : ℝ) ^ 2 := by
      have hx2 : (32 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 := by
        have := mul_le_mul h_x_le_pow8 h_x_le_pow8 (by norm_num) hx0.le
        nlinarith
      have e1 : 32 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 4 :=
        calc 32 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
          _ = tendsto_to_zero_transverse_tendsto.x ^ 4 := by ring
      have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
      exact le_trans e1 (le_trans x_pow_four_le (le_self_pow₀ integral_valued_implies_bounded_denominator (by norm_num)))
    have h_nonneg_7 : 0 ≤ tendsto_to_zero_transverse_tendsto.h := by linarith
    have quot_bound : R.params_x.β * (32 * tendsto_to_zero_transverse_tendsto.x) ≤ tendsto_to_zero_transverse_tendsto.h := by
      have : tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x / (R.q₀ : ℝ) ^ 2 * (32 * tendsto_to_zero_transverse_tendsto.x) ≤ tendsto_to_zero_transverse_tendsto.h := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h32 h_nonneg_7]
      nlinarith [mul_le_mul_of_nonneg_right h_deform_prop (by linarith : (0 : ℝ) ≤ 32 * tendsto_to_zero_transverse_tendsto.x)]
    have h_le_sc_cubed : tendsto_to_zero_transverse_tendsto.h ≤ tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := le_trans h_closure_le (le_self_pow₀ h_lo_le_one (by norm_num))
    have mul_le_trans_bound : 32 * (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * R.q' * R.params_x.β ≤ tendsto_to_zero_transverse_tendsto.q := by
      have h1 : 32 * (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * R.q' * R.params_x.β ≤ R.q' * (R.params_x.β * (32 * tendsto_to_zero_transverse_tendsto.x)) := by
        nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 32 * R.q' * R.params_x.β)]
      have h2 : (R.q' : ℝ) * (R.params_x.β * (32 * tendsto_to_zero_transverse_tendsto.x)) ≤ R.q' * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 :=
        mul_le_mul_of_nonneg_left (le_trans quot_bound h_le_sc_cubed) h_q_prime_pos.le
      linarith
    have h3 : 32 * (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * R.q' ≤ tendsto_to_zero_transverse_tendsto.q / R.params_x.β := by
      rw [le_div_iff₀ h_exponent_pos]; exact mul_le_trans_bound
    have h4 : tendsto_to_zero_transverse_tendsto.q / R.params_x.β ≤ R.sc'.τ * tendsto_to_zero_transverse_tendsto.q := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right witt_map_poly_in_submodule pos_power_term.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
    linarith

end spectral_character_approximation.sieve_support_properties

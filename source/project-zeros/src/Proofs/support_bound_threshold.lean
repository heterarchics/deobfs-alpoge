module

public import Proofs.sieve_weighted_bounds
public import Proofs.combined_shifted_map_entropy
public import Proofs.large_param_existence_2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.section_distance_inequality_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem param_matrix :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p : R.supp,
      haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
      (∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
        (R.L' p).parameter_constraints_diophantine_approximation_main_10 3 R.index_to_component tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q R.q' X full_theorem_hypotheses_bundle) ∧
      (R.L' p).good_norm_condition tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) tendsto_to_zero_transverse_tendsto.q ∧ (R.L' p).good_norm_condition tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) R.q' ∧
      ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 ∧ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 ∧
      (Fintype.card R.irreducible_complex_representation_data : ℝ) * ((R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹) ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / 2 ∧
      0 ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₀, h_nonzero_3⟩ := hF threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max x₀ 3, fun tendsto_to_zero_transverse_tendsto R hx p => ?_⟩
  have hx0 : x₀ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, h_a_le_bound, h_witt_cong, hSd, -, -, h_q_in_omega_set, hcard, h_analytic_closure_5⟩ := h_nonzero_3 tendsto_to_zero_transverse_tendsto R hx0
  obtain ⟨h4, hS', h_degree_bound_31, h_norm_bound_52⟩ := hSd p
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have jac_det_field : (1 : ℝ) ≤ R.Z := by linarith [R.lower_bound_z]
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_q0_ge_two : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.two_le
  have ha := R.a_nonneg
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hxpos : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
  have pow_le_pow_bound_4 : tendsto_to_zero_transverse_tendsto.x ^ (120 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_pow_ineq_2 : tendsto_to_zero_transverse_tendsto.x ^ a ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have power_bound_14 : tendsto_to_zero_transverse_tendsto.x ^ (120 : ℝ) = tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have q_bracket_ne_zero : (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hq_prime : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := one_le_pow₀ (by linarith)
  have h_quadratic_eq : (R.q₀ : ℝ) ^ 10 * tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) ≤ R.Z := by
    calc (R.q₀ : ℝ) ^ 10 * tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ)
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
          rw [← power_bound_14]; exact mul_le_mul q_bracket_ne_zero pow_le_pow_bound_4 (by positivity) (by positivity)
      _ ≤ R.Z := R.z_upper_bound
  have x_pow_le_rz : tendsto_to_zero_transverse_tendsto.x ^ a ≤ R.Z := by
    calc tendsto_to_zero_transverse_tendsto.x ^ a ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := h_pow_ineq_2
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) (hq_prime.trans q_bracket_ne_zero)
      _ ≤ R.Z := R.z_upper_bound
  have h_log_nonneg_59 : 0 < Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_pos (by linarith)
  have nonvanishing_log_representation : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have h_map_poly_ge_one : 1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := Nat.one_le_ceil_iff.2 (by positivity)
  have poly_to_rat_bound : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 3 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 by positivity)
    have linear_le_tower : Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 := pow_le_pow_left₀ h_log_nonneg_59.le nonvanishing_log_representation 2
    have hm : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) = (⌈tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2⌉₊ : ℝ) := rfl
    have v_sub_eq_v_x : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 3 := one_le_pow₀ hx1
    nlinarith
  have h_cube_le_pow : tendsto_to_zero_transverse_tendsto.x ^ 3 ≤ tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have h_x_pow_le : tendsto_to_zero_transverse_tendsto.x ^ 8 ≤ tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have h_q0_pow_bound : (R.q₀ : ℝ) ^ 3 * 2 ≤ (R.q₀ : ℝ) ^ 10 := by
    have h7 : (2 : ℝ) ^ 7 ≤ (R.q₀ : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) h_q0_ge_two 7
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    rw [show (10 : ℕ) = 3 + 7 from rfl, pow_add]; nlinarith
  have h_poly_bound_7 : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    have h_nonempty_3 : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_q0_pow_bound h_nonempty_3]
  have h_bound_54 : 2 * tendsto_to_zero_transverse_tendsto.x ^ 8 ≤ R.Z := by
    have h_nonempty_3 : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_q0_pow_bound h_nonempty_3, one_le_pow₀ (M₀ := ℝ) (show (1:ℝ) ≤ R.q₀ by linarith) (n := 3)]
  have term_awhyvo : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ R.Z := by
    have : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have h_last_result : R.Z ≤ R.Z ^ 3 := le_self_pow₀ jac_det_field (by norm_num)
  have lam_pow_bound := (R.pl p.1 p.2).lower_bound_on_M
  have h_pow_bound_8 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ R.q₀ := by linarith
    rcases (R.mem_supp p.1).1 p.2 with ⟨-, h⟩ | h
    · have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h
      exact this.trans (pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by norm_num))
    · have hQ : ((p.1.1.P : ℕ) : ℝ) ≤ R.q₀ := by
        have h1 : (p.1.1.P : ℕ) ≤ R.q₀ := by
          rw [h]; exact le_of_lt (lt_of_le_of_lt R.q_le_k0 R.k0_lt_q0)
        exact_mod_cast h1
      exact hQ.trans (le_self_pow₀ integral_valued_implies_bounded_denominator (by norm_num))
  have hq_inv : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (p.1.1.P : ℕ))
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := lt_of_lt_of_le (pow_pos (by linarith) _) R.sieve_height_bound
  have ha₀ : 0 < tendsto_to_zero_transverse_tendsto.a₀ := mul_pos hh hxpos
  have hβ : (R.L' p).g.β = tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show (R.L' p).g.β = R.β from R.beta_preserved p.1 p.2, R.β_eq]; rfl
  have h_frac_simplify : tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 = tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have scaled_var_nonneg : 0 ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 := by rw [h_frac_simplify]; positivity
  have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have h_beta_bound_6 : (R.L' p).g.β ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 := by
    rw [hβ, h_frac_simplify]
    calc tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 3 ≤ tendsto_to_zero_transverse_tendsto.a₀ / ((p.1.1.P : ℕ) : ℝ) := div_le_div_of_nonneg_left ha₀.le hq_inv h_pow_bound_8
      _ ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ / ((p.1.1.P : ℕ) : ℝ) := by
          gcongr; exact le_mul_of_one_le_left ha₀.le (by exact_mod_cast h_map_poly_ge_one)
  have h_scaled_variance_bound : tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 ≤ ((R.L' p).A : ℝ) := by
    have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z := by
      show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
      rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]; rfl
    rw [hA, hβ, h_frac_simplify]
    calc tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ / ((p.1.1.P : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ := div_le_self (by positivity) hP1
      _ = (tendsto_to_zero_transverse_tendsto.log_sq_ceiling * (R.q₀ : ℝ) ^ 3) * (tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 3) := by field_simp
      _ ≤ R.Z * (tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h_poly_bound_7 (by positivity)
      _ = tendsto_to_zero_transverse_tendsto.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z := by ring
  refine ⟨fun X full_theorem_hypotheses_bundle h_encard_le => ?_, ?_, hS', ?_, h_scaled_variance_bound, h_beta_bound_6, ?_, scaled_var_nonneg⟩
  · have moller_column_decomposition : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) ≤ R.Z := by
      have hP := (R.pl p.1 p.2).pow_le
      have h5 : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) < (5 : ℝ) ^ Fintype.card tendsto_to_zero_transverse_tendsto.w.D := by
        exact_mod_cast Nat.lt_pow_self (by norm_num)
      have h_rank_bound : (5 : ℝ) ^ Fintype.card tendsto_to_zero_transverse_tendsto.w.D ≤ ((p.1.1.P : ℕ) : ℝ) ^ Fintype.card tendsto_to_zero_transverse_tendsto.w.D :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast lam_pow_bound) _
      linarith
    have zero_character_bounded_denominator : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne tendsto_to_zero_transverse_tendsto.q)
    have q_ne_zero_6 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
    have hlq : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.q := by linarith [tendsto_to_zero_transverse_tendsto.x_sq_log_bound, sq_nonneg tendsto_to_zero_transverse_tendsto.x]
    have log_q_le_z : Real.log tendsto_to_zero_transverse_tendsto.q ≤ R.Z := by
      have h2 : tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
      have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      have norm_inv_two_rat_le_one : (2 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := by linarith
      have h3 : 2 * tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) ≤ (R.q₀ : ℝ) ^ 10 * tendsto_to_zero_transverse_tendsto.x ^ (120 : ℕ) :=
        mul_le_mul_of_nonneg_right norm_inv_two_rat_le_one (by positivity)
      linarith [tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds]
    have h_gamma_bound : (tendsto_to_zero_transverse_tendsto.I : ℝ) ≤ R.Z := tendsto_to_zero_transverse_tendsto.principal_ideal_in_integral_closure.trans x_pow_le_rz
    have hτ1 : R.sc'.τ ≤ 1 := by
      have h1 := R.sc'.tau_le_bound_2
      have he := R.sc'.linear_log_cubic_bound
      have hT := R.sc'.sc_T_lower_bound
      have he0 := R.sc'.chain_edge_lengths_positive
      have h2 : R.sc'.e / R.sc'.T ≤ 1 := by
        rw [div_le_one (by linarith)]
        have : 1 / R.sc'.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have h3 : (R.sc'.e / R.sc'.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h2
      linarith
    have h_l_eq_q : Real.log R.q' ≤ Real.log tendsto_to_zero_transverse_tendsto.q ∨ Fintype.card tendsto_to_zero_transverse_tendsto.w.D = 0 := by
      rcases Nat.eq_zero_or_pos (Fintype.card tendsto_to_zero_transverse_tendsto.w.D) with h0 | h0
      · exact Or.inr h0
      · left
        apply Real.log_le_log q_ne_zero_6
        have h_diff_at_3 : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * R.q' ≤ tendsto_to_zero_transverse_tendsto.q := by
          have h1 : R.sc'.τ * tendsto_to_zero_transverse_tendsto.q / 32 ≤ tendsto_to_zero_transverse_tendsto.q := by
            have := mul_le_mul_of_nonneg_right hτ1 zero_character_bounded_denominator.le
            linarith
          exact h_q_in_omega_set.trans h1
        have : (1 : ℝ) ≤ Fintype.card tendsto_to_zero_transverse_tendsto.w.D := by exact_mod_cast h0
        exact (le_mul_of_one_le_left q_ne_zero_6.le this).trans h_diff_at_3
    have htop : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      unfold main_structure_spectral_character_approximation.top
      push_cast
      have h_inj_2 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ jac_det_field (by norm_num)).trans (Nat.le_ceil _)
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 h_inj_2
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ (((R.L' p).P : ℕ) : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
          apply pow_le_pow_left₀ (Real.exp_pos 1).le
          have he := Real.exp_one_lt_d9
          have : (5 : ℝ) ≤ (((R.L' p).P : ℕ) : ℝ) := by exact_mod_cast lam_pow_bound
          linarith
    refine ⟨h_map_poly_ge_one, term_awhyvo, h_encard_le, ?_, ?_, ?_, ?_, h_a_le_bound, h_witt_cong, h_q_in_omega_set, ?_, h_degree_bound_31⟩
    · show ((Fintype.card (Fin tendsto_to_zero_transverse_tendsto.I) : ℕ) : ℝ) ≤ R.Z ^ 3
      rw [Fintype.card_fin]; linarith
    · exact hcard.trans h_last_result
    · exact h_analytic_closure_5.trans h_last_result
    · show (Fintype.card (Fin tendsto_to_zero_transverse_tendsto.I) : ℝ) * Fintype.card tendsto_to_zero_transverse_tendsto.w.D * Real.log R.q' ≤ R.Z ^ 3
      simp only [Fintype.card_fin]
      rcases h_l_eq_q with h | h
      · have key : ∀ i shifted_val_difference l l' z : ℝ, 0 ≤ i → 0 ≤ shifted_val_difference → 0 ≤ l → l' ≤ l → i ≤ z → shifted_val_difference ≤ z → l ≤ z →
            i * shifted_val_difference * l' ≤ z ^ 3 := by
          intro i shifted_val_difference l l' z hi iterated_deriv_eq hl hll stalk_map_specialization det_nonzero h_l_zero
          have hz : 0 ≤ z := le_trans hi stalk_map_specialization
          have h1 : i * shifted_val_difference * l' ≤ i * shifted_val_difference * l := mul_le_mul_of_nonneg_left hll (mul_nonneg hi iterated_deriv_eq)
          have h2 : i * shifted_val_difference ≤ z * z := mul_le_mul stalk_map_specialization det_nonzero iterated_deriv_eq hz
          have h3 : i * shifted_val_difference * l ≤ z * z * z := mul_le_mul h2 h_l_zero hl (mul_nonneg hz hz)
          calc i * shifted_val_difference * l' ≤ z * z * z := h1.trans h3
            _ = z ^ 3 := by ring
        exact key _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlq h h_gamma_bound moller_column_decomposition log_q_le_z
      · have h0 : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) = 0 := Nat.cast_eq_zero.2 h
        calc (tendsto_to_zero_transverse_tendsto.I : ℝ) * Fintype.card tendsto_to_zero_transverse_tendsto.w.D * Real.log R.q' = 0 := by rw [h0]; ring
          _ ≤ R.Z ^ 3 := pow_nonneg (zero_le_one.trans jac_det_field) 3
    · have h1 : ((tendsto_to_zero_transverse_tendsto.q * (R.L' p).Υ : ℕ) : ℝ) ≤ ((R.L' p).top : ℝ) := by
        push_cast; exact h_norm_bound_52.trans htop
      exact_mod_cast h1
  · obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ := h4
    have five_le_prime_degree : 5 ≤ (R.L' p).P := lam_pow_bound
    have lo_sq_bound : 1 ≤ (R.L' p).Υ := Nat.one_le_pow _ _ (by omega)
    refine ⟨?_, ?_, main_theorem_chain_2_main_implication_chains⟩
    · have h_sc_lo_sq : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast lo_sq_bound
      have zero_character_bounded_denominator : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.q := Nat.cast_nonneg _
      rcases le_or_gt 0 ((R.L' p).sc.Y ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling) with hY | hY
      · have : ((R.L' p).Υ : ℝ) ^ 2 ≤ ((R.L' p).Υ :    ℝ) ^ 4 := pow_le_pow_right₀ h_sc_lo_sq (by norm_num)
        nlinarith
      · nlinarith [sq_nonneg ((R.L' p).Υ : ℝ)]
    · have hP1 : 1 ≤ (R.L' p).P := by omega
      calc (R.L' p).P ^ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) * (R.L' p).Υ ^ 2 ≤ (R.L' p).P ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * (R.L' p).Υ ^ 4 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (Nat.div_le_self _ _)) (Nat.pow_le_pow_right lo_sq_bound (by norm_num))
        _ ≤ tendsto_to_zero_transverse_tendsto.q := s2
  · have : (((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by exact_mod_cast Nat.div_le_self _ _
    change (((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℕ) : ℝ) ≤ R.Z ^ 3
    linarith
  · have h_x_le_pow8 : tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hxpos.le]; norm_cast
    have norm_sum_pos : 0 < R.Z := by linarith
    change (Fintype.card R.irreducible_complex_representation_data : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹) ≤ _
    rw [h_x_le_pow8]
    calc (Fintype.card R.irreducible_complex_representation_data : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹)
        ≤ R.Z * (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * (R.Z ^ 2)⁻¹) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right h_beta_bound_6 (by positivity)) (by rw [hβ]; positivity)
            (by linarith)
      _ = tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 / R.Z := by field_simp
      _ ≤ tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 / (2 * tendsto_to_zero_transverse_tendsto.x ^ 8) := div_le_div_of_nonneg_left scaled_var_nonneg (by positivity) h_bound_54
      _ = tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1 * (tendsto_to_zero_transverse_tendsto.x ^ 8)⁻¹ / 2 := by field_simp

end spectral_character_approximation.section_distance_inequality_bounds

end

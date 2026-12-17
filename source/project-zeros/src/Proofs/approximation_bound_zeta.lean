module

public import Proofs.cell_distance_bound
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.cone_lower_bounds
public import Proofs.shifted_convolution_bound
public import Proofs.modular_decay_bound
public import Proofs.crt_independence_combination
public import Proofs.distance_error_bounds
public import Proofs.error_bound_square_roots
public import Proofs.additive_sieve_properties
public import Proofs.zmod_lift_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

set_option maxHeartbeats 800000 in
theorem main_approximation_bound_zeta_approximation_and_discrepancy (hS : uniform_nonempty_property) :
    ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → decreasing_truncated_sequence_prop m a → (∀ j μ, a j μ ≤ 1) → g.consistent_weighting a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.pairing_map i) →
    ∀ (q' : ℕ) [NeZero q'], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q' → ∀ ζ' : spectral_character_approximation.structure_with_cell_distance_bound w sc q' a,
    ∀ (ceiling_of_N : ℕ) [NeZero ceiling_of_N], (∀ P ∈ sc.ω.S, Nat.Coprime ceiling_of_N P) →
    ∀ (q : ℕ) [NeZero q], (ceiling_of_N : ℝ) * q' * (g.β * sc.T) ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ (M : ℕ) [NeZero M], (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log ((ceiling_of_N * M : ℕ) : ℝ) ≤ sc.T / 2 →
    ∀ (approx_cond_one : w.field_sieve_data sc M a) (h_approx_cond_13 : w.field_sieve_data sc (ceiling_of_N * M) a),
    ∀ (J : w.field_sieve_data sc q a) (X₁ : product_finite_type → ZMod q) (E : product_finite_type → ZMod ceiling_of_N) (X' : product_finite_type → ZMod q'),
      uniform_random_variable (fun o => (X₁ o, E o, X' o)) →
      dist (J.Y (fun o => X₁ o + ((E o).val : ZMod q) + ((ceiling_of_N * (X' o).val : ℕ) : ZMod q)) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair X₁ E))
        (ζ'.Y X' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair X₁ E)) ≤ 10 / sc.T := by
  obtain ⟨cF, hF⟩ := modular_decay_bound hS 10
  refine ⟨cF + 30, ?_⟩
  intro w sc g hR hG q₀ hq₀ mem_iunion_witness l L h_lift_mem_span hL a m hm hst hle hon h_ball_bound_2 q' _ hq' ζ' ceiling_of_N _ hcop q _ hq h_log_inverse_eq M _ hM
    h_log_nonneg_16 h_approx_field h_witness_31 J X₁ E X' hU
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have valued_unique_under_divisibility : sc.e ≤ (sc.T ^ (cF + 30))⁻¹ := hR.1.1
  have term_dkpmwk : g.β⁻¹ ≤ sc.τ := hR.1.2
  have h_bound_122 : sc.T ^ (cF + 30) ≤ g.β := hR.2.2.2.1
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) h_bound_122
  have beta_ne_zero : 0 < g.β := by linarith
  have beta_in_t : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
  have h_lower_bound_21 : 1 ≤ g.β * sc.T := le_trans analytic_approx beta_in_t
  have hD1 : 1 ≤ (g.β * sc.T) ^ (cF + 30) := one_le_pow₀ h_lower_bound_21
  have hD0 : 0 < (g.β * sc.T) ^ (cF + 30) := by linarith
  have t_pow_le_g_pow : sc.T ^ 10 ≤ (g.β * sc.T) ^ (cF + 30) :=
    (pow_le_pow_left₀ (by linarith) beta_in_t 10).trans (pow_le_pow_right₀ h_lower_bound_21 (by omega))
  have card_pos_inst : 1 ≤ ceiling_of_N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne ceiling_of_N)
  have h_one_le_ceil_2 : (1 : ℝ) ≤ ceiling_of_N := by exact_mod_cast card_pos_inst
  have q_in_span_r : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have q_ne_zero_4 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_integral : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have approximation_bound_4 : (q' : ℝ) * (g.β * sc.T) ^ (cF + 30) ≤ q := by
    refine le_trans ?_ hq
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) h_one_le_ceil_2
  have q_in_span : (q : ℝ) ≤ M := le_trans (le_mul_of_one_le_right q_ne_zero_4.le hD1) hM
  have h_q_power_bound : (q' : ℝ) * sc.T ^ 10 ≤ M :=
    le_trans (mul_le_mul_of_nonneg_left t_pow_le_g_pow (by positivity)) (approximation_bound_4.trans q_in_span)
  have hNM : ((ceiling_of_N * M : ℕ) : ℝ) = ceiling_of_N * M := by push_cast; ring
  have m_le_ceiling_mul : (M : ℝ) ≤ ((ceiling_of_N * M : ℕ) : ℝ) := by rw [hNM]; exact le_mul_of_one_le_left h_integral.le h_one_le_ceil_2
  have h_ceiling_le_product : (ceiling_of_N : ℝ) ≤ ((ceiling_of_N * M : ℕ) : ℝ) := by
    rw [hNM]; exact le_mul_of_one_le_right (by linarith) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))
  have h_log_le_t_half : Real.log M ≤ sc.T / 2 := le_trans (Real.log_le_log h_integral m_le_ceiling_mul) h_log_nonneg_16
  have h_log_bound_153 : Real.log ceiling_of_N ≤ sc.T / 2 := le_trans (Real.log_le_log (by linarith) h_ceiling_le_product) h_log_nonneg_16
  have log_sum_bound_3 : Real.log ceiling_of_N + Real.log M ≤ sc.T / 2 := by
    rw [← Real.log_mul (by positivity) h_integral.ne', ← hNM]; exact h_log_nonneg_16
  have h_ceil_bound_exp : ((ceiling_of_N * M : ℕ) : ℝ) ≤ Real.exp (sc.T / 2) :=
    (Real.log_le_iff_le_exp (by rw [hNM]; positivity)).1 h_log_nonneg_16
  have exp_nilpotent_intertiner : Real.exp (sc.T / 2) ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have h_res_eq_zero : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by omega)) (by positivity)) hq'
  have h_intro_55 : main_hypothesis_bundle_main_sieve_estimate cF sc g := main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hR
  have h_option_equiv_eq : (g.β * sc.T) ^ cF ≤ sc.G := le_trans (pow_le_pow_right₀ h_lower_bound_21 (by omega)) hG
  have h_ramification_tower : sc.e * sc.T ^ 20 ≤ 1 := by
    have h_pow_le_pow_48 : (sc.T ^ (cF + 30))⁻¹ ≤ (sc.T ^ 20)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega))
    have := mul_le_mul_of_nonneg_right (valued_unique_under_divisibility.trans h_pow_le_pow_48) (by positivity : (0 : ℝ) ≤ sc.T ^ 20)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  obtain ⟨r, B'', l_pos_pow5⟩ := crt_independence_combination.exists_power_r_divisors (M := M) X₁ E X' hU
  obtain ⟨h_pow_le_pow_29, deriv_u_eq_one, hVr, h_unique_2, w_continuous_on, h_det_unit, hXB, h_surj_8, h_ih_result⟩ := crt_independence_combination.f_prime_additive l_pos_pow5
  let bounded_rational_projection_from_linear_map : ZMod ceiling_of_N × ZMod M × ZMod q' × (ZMod q × ZMod ceiling_of_N) ≃
      (ZMod M × ZMod q') × (ZMod ceiling_of_N × (ZMod q × ZMod ceiling_of_N)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hBX : uniform_random_variable (shifted_pair B'' X') := (indep_pair_iff_probabilistic_independence_bounds_3.1 (independent_family_measure.indep_equiv_map h_pow_le_pow_29 bounded_rational_projection_from_linear_map)).1
  have prob_indep_bounds_2 := indep_pair_iff_probabilistic_independence_bounds_3.1 hBX
  have h_comp_data : uniform_random_variable X' := prob_indep_bounds_2.2.1
  have hLr : Loc r := hVr.2.1
  have loc_b_prime : Loc (crt_independence_combination.combine_mod_product_sub r B'' X₁ E) := h_surj_8.1
  have hLc : Loc (shifted_pair X₁ E) := w_continuous_on.2.1
  have h_loc_10 : Loc B'' := prob_indep_bounds_2.1.1
  have h_loc_pair_2 : Loc (shifted_pair B'' (shifted_pair X₁ E)) := modular_update_probability.loc_pair_fst_snd h_loc_10 hLc Prod.mk
  have h_decomposition : Loc (shifted_pair r (shifted_pair B'' (shifted_pair X₁ E))) := modular_update_probability.loc_pair_fst_snd hLr h_loc_pair_2 Prod.mk
  have hlq : Real.log q ≤ sc.T / 4 := h_log_inverse_eq
  have h_continuous_on : H (shifted_pair X₁ E) ≤ sc.T := by
    refine (entropy_upper_bound_log_card hLc).trans ?_
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul q_ne_zero_4.ne' (by positivity)]
    linarith
  have h_b_le_t : H (crt_independence_combination.combine_mod_product_sub r B'' X₁ E) ≤ sc.T := by
    refine (entropy_upper_bound_log_card loc_b_prime).trans ?_
    rw [ZMod.card]; linarith
  have h_prod_nonneg_2 : H (shifted_pair B'' (shifted_pair X₁ E)) ≤ sc.T := by
    refine (entropy_upper_bound_log_card h_loc_pair_2).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul h_integral.ne' (by positivity), Real.log_mul q_ne_zero_4.ne' (by positivity)]
    linarith
  have hHs : H (shifted_pair r (shifted_pair B'' (shifted_pair X₁ E))) ≤ 2 * sc.T := by
    refine (entropy_upper_bound_log_card h_decomposition).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul h_integral.ne' (by positivity), Real.log_mul q_ne_zero_4.ne' (by positivity)]
    linarith
  have measurable_shifted_pair_2 : measurable_wrt (crt_independence_combination.combine_mod_product_sub r B'' X₁ E) (shifted_pair r (shifted_pair B'' (shifted_pair X₁ E))) := by
    intro ω ω' h
    simp only [shifted_pair, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [crt_independence_combination.combine_mod_product_sub, h1, h2, h3, h4]
  have h_last_mul_zero : measurable_wrt (crt_independence_combination.combine_mod_q X₁ E X') (shifted_pair X' (shifted_pair X₁ E)) := by
    intro ω ω' h
    simp only [shifted_pair, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [crt_independence_combination.combine_mod_q, h1, h2, h3]
  have trans_basis_struct : measurable_wrt (shift_label B'' (lift_vec_to_O X')) (shifted_pair B'' X') := by
    intro ω ω' h
    simp only [shifted_pair, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [shift_label, lift_vec_to_O, h1, h2]
  have h_card_bound_9 : (Fintype.card (ZMod ceiling_of_N) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact h_ceiling_le_product.trans (h_ceil_bound_exp.trans exp_nilpotent_intertiner)
  have h2 := shifted_convolution_distance_bound_zeta_approximation_and_discrepancy w h_witness_31 h_approx_field card_pos_inst hcop hLr h_card_bound_9 deriv_u_eq_one hVr
    (fun d : ZMod ceiling_of_N => ((d.val : ℕ) : ℤ)) h_unique_2
    (by rw [modular_update_probability.prob_of_false (fun o ho => ho (crt_independence_combination.pointwise_eval o))]; linarith [sc.tau_positive_2])
  have card_lt_bound : (Fintype.card (ZMod (ceiling_of_N * M)) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact h_ceil_bound_exp.trans exp_nilpotent_intertiner
  have h_pr_eq : 2 * ceiling_of_N * q' / q + q' / M + q / (ceiling_of_N * M) ≤ sc.τ / 4 := by
    have a1 : (ceiling_of_N : ℝ) * q' / q ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ q_ne_zero_4 hD0]; linarith
    have a2 : (q' : ℝ) / M ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ h_integral hD0]
      have : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (by linarith) hD1) approximation_bound_4
      nlinarith [le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ q) hD1]
    have a3 : (q : ℝ) / (ceiling_of_N * M) ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      nlinarith
    have local_cont_diff_congruence_2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cF + 30) := pow_le_pow_right₀ h_lower_bound_21 (by omega)
    have a_le_t_minus_invR_times_J_with_Q : 16 / (g.β * sc.T) ^ (cF + 30) ≤ sc.τ := by
      refine le_trans ?_ term_dkpmwk
      rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ beta_ne_zero]
      nlinarith
    have e2 : 2 * (ceiling_of_N : ℝ) * q' / q = 2 * ((ceiling_of_N : ℝ) * q' / q) := by ring
    rw [e2]
    have : 1 / (g.β * sc.T) ^ (cF + 30) = (16 / (g.β * sc.T) ^ (cF + 30)) / 16 := by ring
    linarith
  have h1 := shifted_convolution_distance_bound_zeta_approximation_and_discrepancy w h_witness_31 J (ceiling_of_N := 1) le_rfl (fun P _ => Nat.coprime_one_left _) loc_b_prime card_lt_bound h_det_unit hXB
    (fun b : ZMod (ceiling_of_N * M) => ((b.val : ℕ) : ℤ)) h_unique_2 ((crt_independence_combination.measure_bound_disagreement_set l_pos_pow5).trans h_pr_eq)
  have h3 := hF w sc g h_intro_55 h_option_equiv_eq q₀ hq₀ mem_iunion_witness l L h_lift_mem_span hL a m hm hst hle hon h_ball_bound_2 q' h_res_eq_zero M h_q_power_bound h_log_le_t_half h_approx_field B'' X' hBX
  have hC := ζ'.cell M h_q_power_bound h_log_le_t_half h_approx_field B'' X' hBX
  have ideal_restriction_norm_bound := main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_z w h_witness_31 h_unique_2 h_loc_pair_2 h_prod_nonneg_2
  have key := pushforward_distance_error_bounds.distance_triangle_inequality_pushforward_distance_error_bounds w.A h_pow_le_pow_29 measurable_shifted_pair_2 h_ih_result h_surj_8 h_last_mul_zero trans_basis_struct w_continuous_on (h_witness_31.mean _ h_unique_2) (h_approx_field.mean _ deriv_u_eq_one)
    (J.mean _ h_det_unit) (ζ'.mean _ h_comp_data) (h_witness_31.fix _ h_unique_2) (h_approx_field.fix _ deriv_u_eq_one) (J.fix _ h_det_unit) (ζ'.fix _ h_comp_data)
    (by linarith [sc.chain_edge_lengths_positive] : (0 : ℝ) ≤ 50 * sc.e) (by positivity : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹)
    (one_le_pow₀ analytic_approx : (1 : ℝ) ≤ sc.T ^ 3) h_continuous_on h_b_le_t h1 h2 h3 hC ideal_restriction_norm_bound
  exact key.trans (pushforward_distance_error_bounds.error_bound_with_square_roots hT sc.chain_edge_lengths_positive.le h_ramification_tower hHs (by linarith) (by linarith))

end spectral_character_approximation.jacobian_chart_compatibility_lifting

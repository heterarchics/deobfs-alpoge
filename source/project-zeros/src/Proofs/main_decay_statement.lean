module
public import Proofs.bootstrap_iteration
public import Proofs.frequency_grid_asymptotics
public import Proofs.error_term_asymptotic_bounds
public import Proofs.box_extension_closeness
public import Proofs.log_sieve_bounds
public import Proofs.log_bound_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence.sieve_support_decay_approximation
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_bootstrap_existence spectral_character_approximation.sieve_bootstrap_existence.error_term_asymptotic_bounds

def main_decay_statement : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS box_theta_transform : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ box_theta_transform → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc sc' : sieve_parameter_context) (h : ℝ) (k₀ : ℤ), mirror_pair_structure box_theta_transform B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → zmod_equidistribution_main.sieve_condition sc' →
      sieve_certificate_structure ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → initial_construction_property w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ true_side_finset cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → parameter_conditions η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ true_side_finset → (2 : ℝ) ^ true_side_finset ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      total_weight_bound_gap_condition_sieve_construction (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (step_function_two_values e₀ true_side_finset) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      main_construction_type w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (step_function_two_values e₀ true_side_finset) E ρ o ε →
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧ 0 ≤ ε₁ ∧
        o₁ + (ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T) *
              Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) +
            2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤
          x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (approximation_data_admissible_function_sieve w sc' (h * Real.exp (-(k₀ * η))) η
          (fun β : Fin N × Fin r × Fin M' => grid_function_type.exists_J_prime_halved fun k => g β.1 k - β.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

set_option maxHeartbeats 800000 in
theorem main_decay_holds : main_decay_statement := by
  obtain ⟨cd, h_annulus_bound⟩ := main_descent_existence_admissible_function_sieve
  obtain ⟨cr, hres⟩ := existence_of_modified_solution_with_tighter_parameters
  refine ⟨cd + cr + 10000, fun c₄ hc₄ A a₄ ce cS box_theta_transform hce mat_vec_eq_delta B => ⟨100 * (|B| + cd + cr + 100), ?_⟩⟩
  intro x hx η h_cc_nonzero eta_le_one n hn1 hnx w sc sc' h k₀ h_set_eq_singleton hk₀ h_witness_22 hn' hT' hY' coroot_commutes_with_other_e h_omega_tendsto h_sup hsup q _ norm_inv_two_rat_le_one hq3
    r N M' g e₀ true_side_finset cF E ρ o ε D R hr1 hr hN hM' he₀ hNM intro_hypothesis_6 hg nonvanishing_log_representation h_log_ineq_4 h_log_le_5 h_e_eq_zero fourier_parity h_delta_bound_3 rho_cont_diff h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem
    hD hR st
  rw [← hT'] at nonvanishing_log_representation h_log_ineq_4 h_log_le_5 h_eq_image
  have a_mem_q : x ^ box_theta_transform ≤ sc'.T := by rw [hT']; exact h_set_eq_singleton.sc_T_lower_bound
  have h_iterate_sum_bound : (10 : ℝ) ^ 12 ≤ sc'.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h_omega_tendsto.1
  have analytic_approx : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) h_iterate_sum_bound
  have valuation_subring_integral : (0 : ℝ) < sc'.T := lt_of_lt_of_le one_pos analytic_approx
  have h_nonneg_product_8 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) h_cc_nonzero.le
  have h_poly_ineq_6 : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have one_le_h : 1 ≤ h * Real.exp (-(k₀ * η)) := le_trans (one_le_pow₀ analytic_approx) h_sup.t_pow_le_h
  have h_extra_23 : h * Real.exp (-(k₀ * η)) ≤ h := by
    have h_nonneg_7 : 0 < h := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith [Real.exp_pos (-(k₀ * η))]
    calc h * Real.exp (-(k₀ * η)) ≤ h * 1 := mul_le_mul_of_nonneg_left h_poly_ineq_6 h_nonneg_7.le
      _ = h := mul_one h
  generalize hH : h * Real.exp (-(k₀ * η)) = H at st h_sup hsup hD h_extra_23 one_le_h
  have hB0 := abs_nonneg B
  have h_cast_nonneg : (0 : ℝ) ≤ cd := Nat.cast_nonneg _
  have h_cast_nonneg_2 : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hx0 : 10000 + 100 * |B| + 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have reduce_polynomial_identity_to_S : ∀ k : ℕ, 100 * x ^ k ≤ x ^ k * x := fun k => by
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ x by linarith) (pow_nonneg hxpos.le k)
    linarith
  have h_aeval_simp : 100 * |B| ≤ x := by linarith
  have h_lower_bound_x : 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have eval_nonzero : x ^ c₄ ≤ sc'.T := h_sup.sc_T_lower_bound
  have hHT : sc'.T ^ c₄ ≤ H := h_sup.t_pow_le_h
  have log_b_nonneg_2 := spectral_character_approximation.sieve_construction_estimates.log_bound h_sup hxpos
  have h_c4_ge_one : (1 : ℝ) ≤ c₄ := by exact_mod_cast (by omega : 1 ≤ c₄)
  have h_finite_place_norm : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have h_log_nonneg_55 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_t_le_h_t : sc'.T ≤ H * sc'.T := le_mul_of_one_le_left valuation_subring_integral.le one_le_h
  have height_times_period : 1 ≤ H * sc'.T := analytic_approx.trans h_t_le_h_t
  have log_nonneg_27 : 0 ≤ Real.log (H * sc'.T) := Real.log_nonneg height_times_period
  have hb_ne_zero : B * Real.log x ≤ |B| * x :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) h_log_nonneg_55).trans (mul_le_mul_of_nonneg_left h_finite_place_norm hB0)
  have log_product_bound_2 : Real.log (H * sc'.T) ≤ |B| * x := by
    have := mul_le_mul_of_nonneg_right h_c4_ge_one log_nonneg_27
    linarith
  have log_nonneg_7 : 0 ≤ Real.log sc'.T := Real.log_nonneg analytic_approx
  have log_bound_16 : Real.log sc'.T ≤ |B| * x := (Real.log_le_log valuation_subring_integral h_t_le_h_t).trans log_product_bound_2
  have h_cubic_bound_15 : 30 * (|B| * x) ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show 30 * |B| ≤ x by linarith) hxpos.le
    linarith
  have t_pow_le_h_2 : sc'.T ^ 14 ≤ H := le_trans (pow_le_pow_right₀ analytic_approx (show 14 ≤ c₄ by omega)) hHT
  have h_rat_in_o : 10000 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) ≤ box_theta_transform := le_trans (Nat.mul_le_mul (by omega) (by omega)) mat_vec_eq_delta
  have hu : x ^ (10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1)) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have := power_inequality_inversion hx1 valuation_subring_integral _ 1000 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) * 1000 ≤ box_theta_transform by omega)) a_mem_q)
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = 1 / 1000 by norm_num] at this
  have hw : x ^ (⌈A⌉₊ + ⌈a₄⌉₊ + 6) ≤ sc'.T ^ (1 / 243 : ℝ) := by
    have := power_inequality_inversion hx1 valuation_subring_integral _ 243 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show (⌈A⌉₊ + ⌈a₄⌉₊ + 6) * 243 ≤ box_theta_transform by omega)) a_mem_q)
    rwa [show ((243 : ℕ) : ℝ)⁻¹ = 1 / 243 by norm_num] at this
  have x1_div_a_le_s : (1 : ℝ) ≤ x ^ ⌈a₄⌉₊ := one_le_pow₀ hx1
  have hua : x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    rw [← pow_add, ← pow_add]
    exact le_trans (pow_le_pow_right₀ hx1 (show ⌈a₄⌉₊ + ⌈a₄⌉₊ + 9 ≤ 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) by omega)) hu
  have h_closed_ball_prop : 1 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ := one_le_mul_of_one_le_of_one_le x1_div_a_le_s x1_div_a_le_s
  have h_lower_bound_11 : x ^ 9 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 := le_mul_of_one_le_left (by positivity) h_closed_ball_prop
  have hu0 : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := by positivity
  have hu_basis : 3 * sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := tenth_root_dominates_three valuation_subring_integral (by
    linarith [reduce_polynomial_identity_to_S 1, reduce_polynomial_identity_to_S 2, pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num)])
  have h_nm_one_le : (1 : ℝ) ≤ ((N * M' : ℕ) : ℝ) := by exact_mod_cast (by simpa using Nat.mul_le_mul hN hM' : 1 ≤ N * M')
  have h_analytic_at : x ^ a₄ ≤ x ^ ⌈a₄⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a₄)
  have hX1 : (1 : ℝ) ≤ x ^ a₄ := h_nm_one_le.trans hNM
  have n_le_x_2 : (n : ℝ) ≤ x :=
    hnx.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans (Real.rpow_one x).le)
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have h_rprime_le_card : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have n1_bound : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_conj_apply : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have card_eq_prod : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * r := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have adjoin_map_def : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * n := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hcF : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) ≤ ((N * M' : ℕ) : ℝ) * n := by
    have h1 : ((n - r : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n r
    have h2 : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h_inverse_ext : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ a₄ * (2 * x) := by
    rw [h_conj_apply]
    exact mul_le_mul hNM (by linarith) (by positivity) (by positivity)
  have h_witness_63 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ ⌈a₄⌉₊ * (2 * x) :=
    h_inverse_ext.trans (mul_le_mul_of_nonneg_right h_analytic_at (by positivity))
  have h_sigma_comp_eq : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := by
    rw [h_conj_apply, card_eq_prod]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_card_bound_18 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ x ^ a₄ * x := by
    rw [card_eq_prod]
    exact mul_le_mul hNM (hrn.trans n_le_x_2) (by positivity) (by positivity)
  have h_sigma_prop : (1 : ℝ) ≤ Fintype.card (Fin N × Fin r × Fin M') := by
    rw [card_eq_prod]
    exact one_le_mul_of_one_le_of_one_le h_nm_one_le h_rprime_le_card
  have prop_2 : (1 : ℝ) ≤ Fintype.card (Fin N × Fin n × Fin M') := by
    rw [adjoin_map_def]
    exact one_le_mul_of_one_le_of_one_le h_nm_one_le n1_bound
  have h_nested_eval_mem : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ≤ x ^ ⌈a₄⌉₊ * x := by
    rw [adjoin_map_def]
    exact mul_le_mul (hNM.trans h_analytic_at) n_le_x_2 (by positivity) (by positivity)
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_two_2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have h_norm_bound_22 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_log_five : Real.log 5 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h_log_bound_10 : Real.log q + 10 * Real.log sc'.T ≤ (true_side_finset : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity) h_log_ineq_4
    rw [Real.log_mul zero_character_bounded_denominator.ne' (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have h_log_bound_47 : (true_side_finset : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc'.T := by
    have := Real.log_le_log (by positivity) h_log_le_5
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) zero_character_bounded_denominator.ne', Real.log_pow,
      Real.log_pow] at this
    push_cast at this
    linarith
  push_cast at nonvanishing_log_representation
  have cf_log_nonneg : 0 ≤ (cF : ℝ) * Real.log sc'.T := mul_nonneg (Nat.cast_nonneg _) log_nonneg_7
  have h_e0_pos : (0 : ℝ) ≤ e₀ := Nat.cast_nonneg _
  have log_two_bound_3 : (e₀ : ℝ) * Real.log 2 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_log_two_2.le h_e0_pos
    linarith
  have log_bound_inequality_2 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ (e₀ : ℝ) * Real.log 2 := by linarith
  have log_bound_ineq : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ x ^ 2 := log_bound_inequality_2.trans log_two_bound_3
  have h_log_bound_38 : (cS : ℝ) * Real.log sc'.T ≤ x ^ 2 := by
    have : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) h_norm_bound_22
    linarith
  have hlm : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (power_of_two_from_index r (step_function_two_values e₀ true_side_finset) α) =
      ((step_function_two_values e₀ true_side_finset α.2 : ℕ) : ℝ) * Real.log 2 := by
    intro α
    unfold power_of_two_from_index
    push_cast
    exact Real.log_pow _ _
  have valuation_nonneg := reduce_polynomial_identity_to_S 2
  have hx12 := reduce_polynomial_identity_to_S 1
  have h_reduce_poly := reduce_polynomial_identity_to_S 3
  have h_log_bound_145 : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (power_of_two_from_index r (step_function_two_values e₀ true_side_finset) α) ≤ 2 * x ^ 3 := by
    intro α
    rw [hlm]
    unfold step_function_two_values
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have forall_index : ∀ α : (Fin N × Fin M') × Fin (r + 1),
      (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log (power_of_two_from_index r (step_function_two_values e₀ true_side_finset) α) := by
    intro α
    rw [hlm]
    unfold step_function_two_values
    split_ifs
    · exact log_bound_inequality_2
    · linarith
  have hqz : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (power_of_two_from_index r (step_function_two_values e₀ true_side_finset) α) ≤ x ^ 4 :=
    fun α => (h_log_bound_145 α).trans (by linarith [pow_nonneg hxpos.le 3])
  have coordinate_satisfies_H : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1
  have max_one_bound : max (Real.log sc'.Y) 0 ≤ |B| * x := max_le (h_sup.log_y_bound_4.trans hb_ne_zero) (by positivity)
  have h_lo_nonneg_2 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ x ^ 3 := by
    have h1 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ (3 * x) * (|B| * x) :=
      mul_le_mul (by linarith) max_one_bound (le_max_right _ _) (by positivity)
    have h2 : 3 * |B| * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlo : ((sc'.n : ℝ) + 2) * Real.log sc'.Y + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    rw [hn']
    have h1 : ((n : ℝ) + 2) * Real.log sc'.Y ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) h_norm_bound_22
    linarith
  have h_cubic_root_bound : 100 * x ^ 3 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [reduce_polynomial_identity_to_S 4, reduce_polynomial_identity_to_S 5, reduce_polynomial_identity_to_S 6, reduce_polynomial_identity_to_S 7, reduce_polynomial_identity_to_S 8, pow_nonneg hxpos.le 3, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6,
      pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have h_x_sq_le_t : x ^ 2 ≤ sc'.T := by linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hUT : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T / 4 := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hsupp := hsup r (by omega) (((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
    cS * Real.log sc'.T) (sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T) hlo hUT
  have h_one_le_t_pow_2 : ∀ c : ℕ, c ≤ ce → sc'.e ≤ (sc'.T ^ c)⁻¹ := fun c hc => by
    rw [coroot_commutes_with_other_e, ← hT']
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hc)
  have hed : sc'.e ≤ (sc'.T ^ cd)⁻¹ := h_one_le_t_pow_2 cd (by omega)
  have positive_definite_lattice_reduction_holds : sc'.e ≤ (sc'.T ^ cr)⁻¹ := h_one_le_t_pow_2 cr (by omega)
  have h_theta_param_2 : ∀ α : (Fin N × Fin M') × Fin (r + 1), (wrapped_shifted_frequency_grid r (fun α : Fin N × Fin M' => g α.1) α).valid_encoding_structure_conditional_midpoint_protocol r 0 (log_threshold_exponent η) :=
    property_error_term_asymptotic_bounds h_cc_nonzero (fun ℓ k hk => intro_hypothesis_6 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k)
  have h_sigma_property : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ 2 * x ^ ⌈a₄⌉₊ * x ^ 5 := by
    have := mul_le_mul_of_nonneg_right h_witness_63 (by positivity : (0 : ℝ) ≤ x ^ 4)
    linarith
  have pow_ineq_2 : 2 * x ^ 5 ≤ x ^ 9 := by
    linarith [reduce_polynomial_identity_to_S 5, reduce_polynomial_identity_to_S 6, reduce_polynomial_identity_to_S 7, reduce_polynomial_identity_to_S 8, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have h_power_bound_28 : x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hua
    have := mul_le_mul_of_nonneg_right x1_div_a_le_s (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ 9)
    linarith
  have hcz : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine h_sigma_property.trans (le_trans ?_ h_power_bound_28)
    have := mul_le_mul_of_nonneg_left pow_ineq_2 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have t_pow_le_t : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by linarith
  have card_x_pow_bound : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T := hcz.trans t_pow_le_t
  have h_cz : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right h_sigma_comp_eq (by positivity)) hcz
  have h_card_bound_60 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T := h_cz.trans t_pow_le_t
  have sieve_card_bound : parameter_constraints_predicate_height_bounds ((H * sc'.T) ^ 2) sc'.T (1 / sc'.T) :=
    asymptotic_bound_from_growth h_iterate_sum_bound (le_trans (pow_le_pow_right₀ analytic_approx (show 3 ≤ c₄ by omega)) hHT)
      (le_trans (pow_le_pow_right₀ height_times_period (show 280 ≤ c₄ by omega)) h_sup.scale_bound)
  have sigma_left_inverse : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have hs1 : (1 : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := h_sigma_prop.trans h_sigma_comp_eq
    have h1 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤
        x ^ ⌈a₄⌉₊ * (x ^ ⌈a₄⌉₊ * (2 * x)) :=
      mul_le_mul (rho_cont_diff.trans h_analytic_at) ((hsq _ hs1).trans h_witness_63) (Real.sqrt_nonneg _) (by positivity)
    refine h1.trans (le_trans ?_ hua)
    have h2 : 2 * x ≤ x ^ 9 := by
      have := pow_le_pow_right₀ hx1 (by norm_num : 2 ≤ 9)
      linarith [reduce_polynomial_identity_to_S 1]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊)
    linarith
  have h_has_fderiv_2 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T / 2 := by linarith
  have h_size_bound_5 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) + 1 / sc'.T ≤ sc'.T / 2 := by
    have : 1 / sc'.T ≤ 1 := (div_le_one valuation_subring_integral).mpr analytic_approx
    linarith
  have h_alg_indep_apply : (0 : ℝ) ≤ H := by linarith
  have h_decomposition : ∀ s : ℕ, ((step_function_two_values e₀ true_side_finset s : ℕ) : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    intro s
    unfold step_function_two_values
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have interpolation_eq_sum : total_weight_bound_gap_condition_sieve_construction H η r (fun α : Fin N × Fin M' => g α.1) (step_function_two_values e₀ true_side_finset) E ≤ H * sc'.T := by
    refine (entropy_bound_with_side_e0 (Λ := Fin N × Fin M') h_alg_indep_apply h_cc_nonzero eta_le_one (fun α : Fin N × Fin M' => g α.1) (fun ℓ k => hg ℓ.1 k) (step_function_two_values e₀ true_side_finset) E (2 * x ^ 3) h_decomposition).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ h_alg_indep_apply
    have h_mul_ineq_2 := mul_le_mul_of_nonneg_right (hrn.trans n_le_x_2) (pow_nonneg hxpos.le 3)
    have reduction_coordinate_height_dichotomy : 3 * (r : ℝ) * (2 * x ^ 3) + E ≤ 7 * x ^ 6 := by
      linarith [reduce_polynomial_identity_to_S 4, reduce_polynomial_identity_to_S 5, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5]
    have hc1 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * (3 * (r : ℝ) * (2 * x ^ 3) + E) ≤
        (x ^ ⌈a₄⌉₊ * (2 * x)) * (7 * x ^ 6) :=
      mul_le_mul h_witness_63 reduction_coordinate_height_dichotomy (by positivity) (by positivity)
    have h7 : 14 * x ^ 7 ≤ x ^ 9 := by
      linarith [reduce_polynomial_identity_to_S 7, reduce_polynomial_identity_to_S 8, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
    have norm_inv_two_complex_le_one := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have h_lower_bound_h : 2 * 10 ^ 10 ≤ H * sc'.T := le_trans (by norm_num) (h_iterate_sum_bound.trans h_t_le_h_t)
  have h_scaled_bound_3 : 2 * (H * sc'.T) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h_lower_bound_h (by linarith : (0 : ℝ) ≤ H * sc'.T)
    linarith
  have h_norm_bound_18 : total_weight_bound_gap_condition_sieve_construction H η r (fun α : Fin N × Fin M' => g α.1) (step_function_two_values e₀ true_side_finset) E ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have h_log_sq_bound_2 : Real.log ((H * sc'.T) ^ 2) ≤ x ^ 2 := by
    rw [Real.log_pow]
    push_cast
    linarith
  have h_pow_le_h_2 : sc'.T ^ 7 ≤ H := le_trans (pow_le_pow_right₀ analytic_approx (show 7 ≤ 14 by norm_num)) t_pow_le_h_2
  have log_power_bound : sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ sc'.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (h_log_sq_bound_2.trans h_x_sq_le_t) (by positivity : (0 : ℝ) ≤ sc'.T ^ 6)
    linarith
  have power_seven_leq : sc'.T ^ 7 ≤ H * sc'.T := h_pow_le_h_2.trans (le_mul_of_one_le_right h_alg_indep_apply analytic_approx)
  have norm_quotient_ge_one : total_weight_bound_gap_condition_sieve_construction H η r (fun α : Fin N × Fin M' => g α.1) (step_function_two_values e₀ true_side_finset) E +
      sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have tail_in_u : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (power_of_two_from_index r (step_function_two_values e₀ true_side_finset) α) + 30 * Real.log sc'.T ≤
      sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    have := h_log_bound_145 α
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hloc : ∀ c : ℕ, (c : ℝ) ≤ cd + cr → ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
      cS * Real.log sc'.T + (c + 30) * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun c hc => by
    have h1 : ((c : ℝ) + 30) * Real.log sc'.T ≤ x * (|B| * x) :=
      mul_le_mul (by linarith) log_bound_16 log_nonneg_7 (by linarith)
    have h2 : |B| * x * x ≤ x * x * x := by
      have := mul_le_mul_of_nonneg_right (by linarith : |B| ≤ x) (by positivity : (0 : ℝ) ≤ x * x)
      linarith
    have h3 : (r : ℝ) * Real.log 5 ≤ x * 4 := mul_le_mul (hrn.trans n_le_x_2) h_log_five h_norm_bound_22 (by linarith)
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hloc_apply := hloc cd (by linarith)
  have h_local_result := hloc cr (by linarith)
  have linarith_step : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    have : 0 ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 := mul_nonneg (by positivity) (le_max_right _ _)
    linarith
  have map_cast_mul : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hpos : 0 < Fintype.card (Fin N × Fin r × Fin M') := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hN (Nat.mul_pos hr1 hM')
  obtain ⟨s1, -, -⟩ := h_annulus_bound (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := log_threshold_exponent η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (radius_val := 1 / sc'.T) (fin_sum_equiv_error_term_asymptotic_bounds N r M') h_omega_tendsto hed hsupp h_theta_param_2
    forall_index hqz coordinate_satisfies_H hcz sieve_card_bound h_has_fderiv_2 card_x_pow_bound h_norm_bound_18 tail_in_u hloc_apply linarith_step map_cast_mul hpos st
  have h_log_inequality_3 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log q := log_bound_ineq.trans norm_inv_two_rat_le_one
  have scaled_t_bound_2 : ∀ a : Fin N × Fin r × Fin M', (q : ℝ) * sc'.T ^ 4 ≤
      (power_of_two_from_index r (step_function_two_values e₀ true_side_finset) (fin_sum_equiv_error_term_asymptotic_bounds N r M' (Sum.inl a)) : ℝ) := by
    intro a
    rw [inl_equals_power_two]
    push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (Nat.cast_nonneg _)) h_log_ineq_4
  have h_diag_im_lower_bound : 1 ≤ Fintype.card (Fin N × Fin r × Fin M') := hpos
  obtain ⟨s2, -, -⟩ := hres (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := log_threshold_exponent η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (radius_val := 1 / sc'.T) (fun _ => q) h_omega_tendsto positive_definite_lattice_reduction_holds hsupp
    (fun a => h_theta_param_2 _) (fun a => forall_index _) (fun a => hqz _) coordinate_satisfies_H h_cz sieve_card_bound h_size_bound_5 h_card_bound_60 norm_quotient_ge_one (fun a => tail_in_u _) h_local_result linarith_step
    map_cast_mul scaled_t_bound_2 (fun _ => h_log_inequality_3) h_diag_im_lower_bound s1
  have h_poly_decomp_2 : (fun a : Fin N × Fin r × Fin M' =>
      wrapped_shifted_frequency_grid r (fun α : Fin N × Fin M' => g α.1) (fin_sum_equiv_error_term_asymptotic_bounds N r M' (Sum.inl a))) =
      fun β : Fin N × Fin r × Fin M' => grid_function_type.exists_J_prime_halved fun k => g β.1 k - β.2.1 :=
    funext fun a => inl_shift g a
  rw [h_poly_decomp_2] at s2
  have tail_sum_nonneg_3 : 0 ≤ o₁ sc' := by unfold o₁ zmod_equidistribution_main.sieve_decay_power; positivity
  refine ⟨_, _, _, _, ?_, ?_, add_nonneg (add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _)) tail_sum_nonneg_3) tail_sum_nonneg_3, ?_, ⟨s2⟩⟩
  ·
    have h3 : 3 * sc'.T ^ 7 ≤ sc'.T ^ 14 := by
      have := pow_le_pow_right₀ analytic_approx (by norm_num : 8 ≤ 14)
      have h_fact_dvd := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ sc'.T by linarith) (pow_nonneg valuation_subring_integral.le 7)
      linarith
    linarith
  ·
    exact main_inequality_bound_error_term_asymptotic_bounds (by linarith) h_aeval_simp analytic_approx hX1 rho_cont_diff (h_sigma_prop.trans h_sigma_comp_eq) h_inverse_ext h_sigma_prop h_card_bound_18 log_nonneg_7 log_bound_16 hR
  ·
    have hcc : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ 4 * Fintype.card (Fin N × Fin r × Fin M') := by
      rw [h_conj_apply, card_eq_prod]
      have := mul_le_mul_of_nonneg_left (show (r : ℝ) + 1 ≤ 4 * r by linarith)
        (by positivity : (0 : ℝ) ≤ ((N * M' : ℕ) : ℝ))
      linarith
    exact error_term_inequality_T_substitution ⌈A⌉₊ ⌈a₄⌉₊ (by linarith) analytic_approx hw hε0 epsilon_minus_one_mem (Nat.le_ceil A) h_eq_image (by unfold o₁ zmod_equidistribution_main.sieve_decay_power; rfl) prop_2 h_nested_eval_mem
      (hcF.trans adjoin_map_def.symm.le) (by linarith) hcc

end spectral_character_approximation.sieve_bootstrap_existence.sieve_support_decay_approximation

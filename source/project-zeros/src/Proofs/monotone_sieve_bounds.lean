module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.ratio_step_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.truncated_sequence_sieve_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant spectral_character_approximation.matrix_word_data

theorem le_empty_index_trivial {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    (ξ : approximation_data_field_sieve_construction w (∀ α, ZMod (Q α))) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) : Le zmod_shift_add ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => zmod_shift_add (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

theorem monotone_transfer {r : ℕ} {k₀ k₁ : ℤ} {ω P : grid_function_type} (hr : 1 ≤ r) (hP : P.valid_encoding_structure_conditional_midpoint_protocol r k₀ k₁)
    (hs : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ P j k) :
    ω.valid_encoding_structure_conditional_midpoint_protocol r k₀ k₁ := by
  obtain ⟨_, h1, h2, h3⟩ := hP
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => (hle j k).trans (h1 j k),
    fun j k hj => le_antisymm ((hle j k).trans (h2 j k hj).le) (by positivity), fun j k kernel_nonzero_2 => h3 j k ?_⟩
  · have h := hs j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have key : ((ω (j + 1) k : ℝ≥0) : ℝ) ≤ ω j k := by
      by_contra hlt
      push_neg at hlt
      nlinarith [mul_pos (by linarith : (0 : ℝ) < r) (sub_pos.mpr hlt)]
    exact_mod_cast key
  · intro hz
    apply kernel_nonzero_2
    exact le_antisymm (hz ▸ hle j k) (by positivity)

theorem upper_monotone {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {R o o' : ℝ} (h : approximable_by_ball y R o)
    (ho : o ≤ o') : approximable_by_ball y R o' := fun X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans ho⟩

theorem sieve_auxiliary_monotone_in_k {sc : sieve_parameter_context} (hT : 1 ≤ sc.T) {k k' : ℕ} (hk : k ≤ k') : zmod_equidistribution_main.sieve_decay_power sc k ≤ zmod_equidistribution_main.sieve_decay_power sc k' := by
  unfold zmod_equidistribution_main.sieve_decay_power
  apply Real.rpow_le_rpow_of_exponent_le hT
  have : ((1 / 3 : ℝ)) ^ k' ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  linarith

theorem inverse_T_bounded_by {sc : sieve_parameter_context} (hT : 1 ≤ sc.T) : sc.T⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
  unfold zmod_equidistribution_main.sieve_decay_power
  rw [← Real.rpow_neg_one]
  apply Real.rpow_le_rpow_of_exponent_le hT
  norm_num

theorem relation_monotone_zero_params {c : ℕ} {Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U h_real_value US zc δ δ₁ o e Λ : ℝ}
    (hR : main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc δ δ₁ o e Λ) :
    main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 :=
  ⟨hR.env, hR.ceiling_step_bound, hR.kappa_z_bound, hR.exp_neg_keta_le_three_pow, hR.inv_beta_le_theta, hR.r_le, hR.theorem_sieve_with_prime_q0, hR.bound_le_lo, hR.bound_by_t_pow,
    hR.u_upper_bound, hR.us_le_sc_bound, hR.U_at_least_100, hR.base_log_h_leq_log_hT, hR.parameter_bound_2, hR.card_le, hR.theta_sq_bound_3, le_rfl, le_rfl, le_rfl,
    le_rfl, le_rfl⟩


theorem sum_constant_over_fintype {s δ e1 bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2 h_weight κ u v rho_param rho_x_equals_T o radius_val h_cone_exists C1 : ℝ} (hs : 1 ≤ s) (hδ : 0 ≤ δ)
    (he1 : 0 ≤ e1) (one_lt_e : e1 ≤ h_weight) (h_e_sq_le_iterate : 0 ≤ bounded_height_and_index_main_implication) (h_tail_sum_2 : bounded_height_and_index_main_implication ≤ h_weight) (h_approx_bound_15 : 0 ≤ nonzero_weight_existence_main_implication_chains_2) (approx_const_exp_bound : nonzero_weight_existence_main_implication_chains_2 ≤ h_weight)
    (hκ : κ ≤ 2 * h_weight) (hu : u ≤ h_weight) (cons_le_sum_pairs : 0 ≤ v) (boolean_component_weight : v ≤ h_weight) (h_nonvanishing_11 : 0 ≤ rho_param) (hrx : 0 ≤ rho_x_equals_T) (ho : 0 ≤ o)
    (hδr : 0 ≤ radius_val) (spectrum_map_comp : 0 ≤ C1) :
    δ * s + e1 * s + 8 * κ + bounded_height_and_index_main_implication + 20 * (nonzero_weight_existence_main_implication_chains_2 + C1 * (rho_x_equals_T * o + radius_val)) + u
        + 2 * ((h_cone_exists * h_weight + h_cone_exists * rho_param) * s + h_cone_exists * h_weight + h_cone_exists * v) ≤
      (δ + (100 + 10 * |h_cone_exists| + 20 * C1) * h_weight + (100 + 10 * |h_cone_exists| + 20 * C1) * rho_param
        + (100 + 10 * |h_cone_exists| + 20 * C1) * rho_x_equals_T * o + (100 + 10 * |h_cone_exists| + 20 * C1) * radius_val - 2 * e1) * s := by
  have hs0 : 0 ≤ s := by linarith
  have w_pos_seven : 0 ≤ h_weight := he1.trans one_lt_e
  have hA := abs_nonneg h_cone_exists
  have submatrix_inv_mul_eq_id := le_abs_self h_cone_exists
  have up : ∀ x : ℝ, 0 ≤ x → x ≤ x * s := fun x hx => le_mul_of_one_le_right hx hs
  have f1 : h_cone_exists * h_weight * s ≤ |h_cone_exists| * h_weight * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right submatrix_inv_mul_eq_id w_pos_seven) hs0
  have f2 : h_cone_exists * rho_param * s ≤ |h_cone_exists| * rho_param * s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right submatrix_inv_mul_eq_id h_nonvanishing_11) hs0
  have swap_first_second_components : h_cone_exists * h_weight ≤ |h_cone_exists| * h_weight * s :=
    (mul_le_mul_of_nonneg_right submatrix_inv_mul_eq_id w_pos_seven).trans (up _ (mul_nonneg hA w_pos_seven))
  have pair_four_eq_and : h_cone_exists * v ≤ |h_cone_exists| * h_weight * s :=
    ((mul_le_mul_of_nonneg_right submatrix_inv_mul_eq_id cons_le_sum_pairs).trans (mul_le_mul_of_nonneg_left boolean_component_weight hA)).trans (up _ (mul_nonneg hA w_pos_seven))
  have pair_five_eq_ex : h_weight ≤ h_weight * s := up _ w_pos_seven
  have G_property_6 : C1 * rho_x_equals_T * o ≤ C1 * rho_x_equals_T * o * s := up _ (mul_nonneg (mul_nonneg spectrum_map_comp hrx) ho)
  have G_property_7 : C1 * radius_val ≤ C1 * radius_val * s := up _ (mul_nonneg spectrum_map_comp hδr)
  have g_satisfies_property_8 : e1 * s ≤ h_weight * s := mul_le_mul_of_nonneg_right one_lt_e hs0
  have g1 : 0 ≤ C1 * h_weight * s := mul_nonneg (mul_nonneg spectrum_map_comp w_pos_seven) hs0
  have g2 : 0 ≤ |h_cone_exists| * h_weight * s := mul_nonneg (mul_nonneg hA w_pos_seven) hs0
  have eta2_over_eta3_cubed : 0 ≤ rho_param * s := mul_nonneg h_nonvanishing_11 hs0
  have analytic_zeta_polynomial_dependence_result : 0 ≤ |h_cone_exists| * rho_param * s := mul_nonneg (mul_nonneg hA h_nonvanishing_11) hs0
  have integer_null_vector_existence_result : 0 ≤ C1 * rho_param * s := mul_nonneg (mul_nonneg spectrum_map_comp h_nonvanishing_11) hs0
  have auxiliary_lie_divisor_coefficient_bound : 0 ≤ rho_x_equals_T * o * s := mul_nonneg (mul_nonneg hrx ho) hs0
  have main_hypotheses_implication_lie_lattice_entry_bounds : 0 ≤ |h_cone_exists| * rho_x_equals_T * o * s := mul_nonneg (mul_nonneg (mul_nonneg hA hrx) ho) hs0
  have secondary_hypotheses_implication : 0 ≤ radius_val * s := mul_nonneg hδr hs0
  have esymm_small_valuation_identity_gaussian_sum_period_domain : 0 ≤ |h_cone_exists| * radius_val * s := mul_nonneg (mul_nonneg hA hδr) hs0
  have g_ge_ten : 0 ≤ h_weight * s := mul_nonneg w_pos_seven hs0
  nlinarith only [f1, f2, swap_first_second_components, pair_four_eq_and, pair_five_eq_ex, G_property_6, G_property_7, g_satisfies_property_8, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, auxiliary_lie_divisor_coefficient_bound, main_hypotheses_implication_lie_lattice_entry_bounds, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain, g_ge_ten, h_tail_sum_2, approx_const_exp_bound, hκ, hu, hδ]

end spectral_character_approximation.main_sieve_estimate.truncated_sequence_sieve_bounds

module

public import Proofs.grid_index_log_bounds
public import Proofs.gauss_sum_transfer
public import Proofs.weight_profile_sieve
public import Proofs.sieve_certificate
public import Proofs.covering_bound_sieve
public import Proofs.diophantine_sieve_existence_4
public import Proofs.threshold_log_bound
public import Proofs.root_monotonicity_diophantine
public import Proofs.sieve_relation_monotone
public import Proofs.admissible_function_sieve
public import Proofs.logarithm_inequality_bounds
public import Proofs.multi_inequality_chain
public import Proofs.analytic_growth_bounds
public import Proofs.bounded_bilinear_inequality
public import Proofs.log_power_exponential_bounds
public import Proofs.log_power_growth_bounds
public import Proofs.weight_decomposition
public import Proofs.bounded_index_compression_3
public import Proofs.weighted_integral_scaling

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.grid_index_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

set_option maxHeartbeats 800000 in
theorem main_complexity_lower_bound (hH : uniform_nonempty_property) : ∃ (h_threshold : ℕ) (C₃ : ℝ), 0 < C₃ ∧ ∀ ce : ℕ, h_threshold ≤ ce →
    ∀ β₀ cr h_param_2 : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < cr → 0 < h_param_2 → ∃ C : ℝ, 0 < C ∧
    ∀ (ϑ C' A'' : ℝ) (cg : ℕ), 0 < ϑ → ∃ A₁ h₁ : ℝ, 20 ≤ A₁ ∧ 0 < h₁ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ),
    ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₁) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] (local_embedding : Φ × Fin (r + 1) → grid_function_type) (eq eq₁ G' : ℕ),
      cr * n ≤ r → r ≤ n → (Fintype.card Φ : ℝ) ≤ x ^ a → (G' : ℝ) ≤ C' * Real.log x →
      (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq → (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 → eq₁ ≤ eq →
      (eq : ℝ) - eq₁ ≤ h_param_2 * n →
    ∃ (h₀ M' h_fiber_stalk_iso : ℕ), 1 ≤ M' ∧ ((grid_size (beta_threshold β₀) r h₀ * M' : ℕ) : ℝ) ≤ x ^ a' ∧
      10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ ∧ ((h_fiber_stalk_iso + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 ∧
    ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h : ℝ), sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → sc.n = n →
      (r + 1) * Real.log 5 + cg * Real.log sc.T ≤ ((h_fiber_stalk_iso : ℝ) - 1) * Real.log 2 ∧
      ∀ (E D R o ν U δ δ₁ w_real : ℝ)
        (S : weight_structure_sieve_construction_estimates w sc h η (beta_threshold β₀) r Φ (2 ^ eq) (2 ^ eq₁) local_embedding ⌊Real.log (x ^ (-A₁)) / η⌋
          D R o ν (3 * n * Real.log sc.Y) U δ δ₁
          (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))))
        (ζ : ∀ α : Φ × Fin (r + 1), structure_with_cell_distance_bound w sc (2 ^ eq) ((local_embedding α).iterative_join h η)),
        0 ≤ E → E ≤ (n : ℝ) ^ 3 →
        D ≤ h * (∑ α, grid_function_type.wt (local_embedding α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
          h_param_2 * h * Fintype.card (Φ × Fin (r + 1)) * (E + n ^ 2) →
        R ≤ x * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) → o ≤ sc.T ^ (-(13 / 20 : ℝ)) →
        ν ≤ Real.sqrt (h_param_2 * r * Fintype.card (Φ × Fin (r + 1))) →
        sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
        δ ≤ x ^ (-(A₁ / 4)) → δ₁ ≤ x ^ (-(A₁ / 4)) →
        (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) → w_real ≤ (n : ℝ) ^ (-C₃) + x ^ (-(A₁ / 3)) →
        corner_distance_structure S.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (w_real * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        Nonempty (main_construction_type w sc h η r (Λ := Fin (grid_size (beta_threshold β₀) r h₀) × Fin M')
          (fun α => indexed_integer_sequence_from_grid η (beta_threshold β₀) r h₀ α.1) (fun s => h_fiber_stalk_iso + (G' + 1) * s)
          (C * (E + n ^ 2 * Real.log n)) n (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-A''))) := by
  obtain ⟨h_sieve_cover_2, h_sieve_cover, hP⟩ := diophantine_sieve_existence.existence_of_covering_bound_diophantine_sieve_existence hH
  obtain ⟨h_sieve_result_4, orbit_separation, group_action_orbit_separation, orbit_separation_2, hL⟩ := diophantine_sieve_existence.main_existence_theorem_diophantine_sieve_existence_4 hH
  obtain ⟨h_lower_bound_17, hF⟩ := diophantine_sieve_existence.existence_of_parameters_with_bounds_diophantine_sieve_existence (max h_sieve_cover orbit_separation + 10 ^ 8)
  refine ⟨max h_sieve_cover_2 (max h_sieve_result_4 h_lower_bound_17), 3, by norm_num, fun ce hce β₀ cr h_param_2 hβ₀ h_weakly_holomorphic h_basis_ext h_last_arg_2 => ?_⟩
  have h_le_max : h_sieve_cover_2 ≤ ce := le_trans (le_max_left _ _) hce
  have h_le_bound : h_sieve_result_4 ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have h_le_ce : h_lower_bound_17 ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  have hβ : 0 < beta_threshold β₀ := lt_min (by linarith) (by norm_num)
  obtain ⟨CP, conditional_weight_function, h_intro_4, hP'⟩ := hP ce h_le_max (beta_threshold β₀) h_param_2 hβ h_last_arg_2
  obtain ⟨supported_by_K_only, hL'⟩ := hL ce h_le_bound
  obtain ⟨cF, hF'⟩ := hF ce h_le_ce
  refine ⟨group_action_orbit_separation * (CP + 1), by positivity, fun ϑ C' A'' cg h_threshold_pos => ?_⟩
  set K : ℕ := max h_sieve_cover orbit_separation + 10 ^ 8 with hK
  set A : ℝ := |A''| + 4 with hA
  have homogeneous_ideal_mem : 4 ≤ A := by have := abs_nonneg A''; linarith
  set A₁ : ℝ := 30 * A + 40 with hA₁
  refine ⟨A₁, K * (A₁ + 2) + 20 * A + 20, by linarith, by positivity, fun a => ?_⟩
  set b : ℝ := |a| + A₁ + 2 * A + 10 with hb
  set cS : ℕ := max conditional_weight_function (max (supported_by_K_only * 2100) (max cF cg)) + 1 with imag_lower_bound
  refine ⟨|a| + 10 + b * 10 ^ 7, cS * ⌈b⌉₊, fun B => ?_⟩
  obtain ⟨w_sieve_threshold, h_x_in_slice, hS⟩ := diophantine_sieve_existence.exists_threshold_with_log_bound K cS ϑ (100 * (6 * A + 8)) B h_threshold_pos
    (le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) _)) (Nat.le_add_left 1 _)
  set β : ℝ := beta_threshold β₀ with h_degree_bound_27
  have beta_le_one_500 : β ≤ 1 / 500 := min_le_right _ _
  have h_beta_le_min : β ≤ β₀ / 3 := min_le_left _ _
  have next_witness : conditional_weight_function ≤ cS := Nat.le_succ_of_le (le_max_left _ _)
  have supported_by_k_3 : supported_by_K_only * 2100 ≤ cS := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
  have hcF : cF ≤ cS :=
    Nat.le_succ_of_le (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hcg : cg < cS :=
    Nat.lt_succ_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have w_lower_bound_p : h_sieve_cover ≤ K := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have h_le_k_2 : orbit_separation ≤ K := (le_max_right _ _).trans (Nat.le_add_right _ _)
  set Λ : ℝ := 10 ^ 6 / β₀ + 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + h_param_2 + CP + |a| + A + 1) with h_lambda_def
  obtain ⟨x₁, hx₁, hN⟩ := logarithmic_power_growth_estimates.log_power_growth_bound Λ ϑ (10 ^ 4 * (CP + 1)) h_threshold_pos
  refine ⟨max (max w_sieve_threshold x₁) 1, le_max_right _ _, fun x hx η hη eta_bound n hn hn' r Φ _ _ _ local_embedding eq eq₁ G'
    r_lower_bound hrn hΦ hG' heq heq' h_ineq_3 h_diff_bound_2 => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hxS : w_sieve_threshold ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  obtain ⟨lambda_le_bound, h_apply_eq_scaled, h_extra_5, hypothesis_ref_2, h_tuple⟩ :=
    hN x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  have h_witt_vector : 0 < 1 / β := one_div_pos.mpr hβ
  have term_zasiob := div_pos (by norm_num : (0 : ℝ) < 10 ^ 4) hβ
  have h_derivation_apply := div_pos (by norm_num : (0 : ℝ) < 10 ^ 6) hβ₀
  have hB0 := abs_nonneg B
  have h_nonneg_c_prime := abs_nonneg C'
  have ha0 := abs_nonneg a
  have one_le_lambda : 10 ^ 6 / β₀ ≤ Λ := by
    rw [h_lambda_def]; linarith only [term_zasiob, hB0, h_nonneg_c_prime, ha0, h_last_arg_2, h_intro_4, homogeneous_ideal_mem]
  have rank_exp_bound : 10 ^ 4 / β ≤ Λ := by
    rw [h_lambda_def]; linarith only [h_derivation_apply, hB0, h_nonneg_c_prime, ha0, h_last_arg_2, h_intro_4, homogeneous_ideal_mem]
  have card_le_three_2 : 10 ^ 4 * (|B| + |C'| + h_param_2 + CP + |a| + A + 1) ≤ Λ := by
    rw [h_lambda_def]; linarith only [term_zasiob, h_derivation_apply]
  have h_bound_le_lambda : 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + h_param_2 + CP + |a| + A + 1) ≤ Λ := by
    rw [h_lambda_def]; linarith only [h_derivation_apply]
  have h_div_pos_2 : 0 < 300 / β := div_pos (by norm_num) hβ
  have l_pos : 0 ≤ Real.log x := Real.log_nonneg hx1
  have analytic_coord_subalg : 10 ^ 4 ≤ Real.log x := by linarith only [h_apply_eq_scaled, card_le_three_2, hB0, h_nonneg_c_prime, ha0, h_last_arg_2, h_intro_4, homogeneous_ideal_mem]
  have h_x_le_shift : 10 ^ 4 ≤ x := by linarith only [lambda_le_bound, card_le_three_2, hB0, h_nonneg_c_prime, ha0, h_last_arg_2, h_intro_4, homogeneous_ideal_mem]
  have hPL : 3 * |B| + |C'| + h_param_2 + 300 / β + 30 ≤ Real.log x := by
    have exp_t_lower_bound : 300 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [h_apply_eq_scaled, h_bound_le_lambda, exp_t_lower_bound, hB0, h_nonneg_c_prime, ha0, h_last_arg_2, h_intro_4, homogeneous_ideal_mem]
  have h_last_6 : 62 / β ≤ x := by
    have : 62 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, rank_exp_bound, lambda_le_bound]
  have hxr : ∀ p : ℝ, 0 ≤ x ^ p := fun p => Real.rpow_nonneg hx0.le p
  have hxn : ∀ m : ℕ, x ^ (m : ℝ) = x ^ m := fun m => Real.rpow_natCast x m
  have hmono : ∀ p q : ℝ, p ≤ q → x ^ p ≤ x ^ q := fun p q h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hpn : ∀ (m : ℕ) (q : ℝ), (m : ℝ) ≤ q → x ^ m ≤ x ^ q := fun m q h => by
    rw [← hxn m]; exact hmono _ _ h
  have pow_add_rule_2 : ∀ (p : ℝ) (m : ℕ), x ^ p * x ^ m = x ^ (p + m) := fun p m => by
    rw [← hxn m, ← Real.rpow_add hx0]
  have h_x_le_pow : ∀ q : ℝ, 1 ≤ q → x ≤ x ^ q := fun q h => by
    have := hpn 1 q (by exact_mod_cast h); simpa using this
  have block_decomp_2 : Real.log x ^ 6 ≤ x := by
    have h1 := hmono (1 / 2) 1 (by norm_num)
    rw [Real.rpow_one] at h1
    have reduction_coordinate_height_dichotomy := pow_nonneg l_pos 6
    nlinarith only [h1, h_tuple, reduction_coordinate_height_dichotomy, h_intro_4]
  have hnx : (n : ℝ) ≤ x := hn'.trans (by simpa using hmono (0.95 : ℝ) 1 (by norm_num))
  have h_n_ge_four : 10 ^ 4 ≤ (n : ℝ) := by linarith only [h_extra_5, hn, card_le_three_2, hB0, h_nonneg_c_prime, ha0, h_last_arg_2, h_intro_4, homogeneous_ideal_mem]
  have h_finrank_sum : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have h_right_ne_zero : (ceiling_step_count β r : ℝ) ≤ 60 * n / β + 1 := (logarithmic_power_growth_estimates.le_sqrt_scaling hβ beta_le_one_500 h_x_le_shift h_last_6 hnx h_finrank_sum).1
  have h_ceil_plus_one_le : (ceiling_step_count β r : ℝ) + 1 ≤ x ^ 2 := (logarithmic_power_growth_estimates.le_sqrt_scaling hβ beta_le_one_500 h_x_le_shift h_last_6 hnx h_finrank_sum).2
  have hr1 : (r : ℝ) + 1 ≤ 2 * x := by linarith only [h_finrank_sum, hnx, h_x_le_shift]
  have diagonalize_cover_result : (Fintype.card Φ : ℝ) ≤ x ^ |a| := hΦ.trans (hmono _ _ (le_abs_self a))
  have hG'' : (G' : ℝ) ≤ |C'| * Real.log x := hG'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) l_pos)
  obtain ⟨k, from_membership, transfer_prop_a⟩ := exists_nat_pow_near (Real.one_le_rpow hx1 (by linarith : (0 : ℝ) ≤ 2 * A + 2))
    (by norm_num : (1 : ℝ) < 2)
  set h₀ : ℕ := k + 1 with hh₀
  set Θ : ℝ := x ^ b with theta_def
  have h_nonneg_13 : 0 ≤ Θ := Real.rpow_nonneg hx0.le _
  set N₂ : ℕ := ⌈Θ ^ 450⌉₊ with hN₂
  set N₃ : ℕ := ⌈(Θ ^ 2100) ^ 300⌉₊ with hN₃
  set N₄ : ℕ := ⌈(Θ ^ 2100) ^ 700⌉₊ with h_iterate_bound_7
  have h_sum_equals_theta : x ≤ Θ := h_x_le_pow b (by linarith only [ha0, homogeneous_ideal_mem])
  have h_theta_lower_bound : 10 ^ 4 ≤ Θ := le_trans h_x_le_shift h_sum_equals_theta
  have busemann_bundle_factor : 0 < Θ := Real.rpow_pos_of_pos hx0 _
  have h_defect_lower_bound : 1 ≤ Θ := by linarith only [h_theta_lower_bound]
  have h2h : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2) := by rw [hh₀, pow_succ]; linarith only [from_membership]
  have h_bound_130 : (N₂ : ℝ) ≤ 2 * Θ ^ 450 := logarithmic_power_growth_estimates.ceiling_double_bound (one_le_pow₀ h_defect_lower_bound)
  have n3_upper_bound : (N₃ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 300 := logarithmic_power_growth_estimates.ceiling_double_bound (one_le_pow₀ (one_le_pow₀ h_defect_lower_bound))
  have ceiling_double_bound_2 : (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700 := logarithmic_power_growth_estimates.ceiling_double_bound (one_le_pow₀ (one_le_pow₀ h_defect_lower_bound))
  have card_lower_bound_2 : 1 ≤ Fintype.card Φ * N₂ * N₃ * N₄ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Fintype.card_pos (Nat.ceil_pos.mpr (pow_pos busemann_bundle_factor _)))
      (Nat.ceil_pos.mpr (pow_pos (pow_pos busemann_bundle_factor _) _))) (Nat.ceil_pos.mpr (pow_pos (pow_pos busemann_bundle_factor _) _))
  have h_grid_bound_2 : ((grid_size β r h₀ * (Fintype.card Φ * N₂ * N₃ * N₄) : ℕ) : ℝ) ≤ x ^ (|a| + 10 + b * 10 ^ 7) :=
    logarithmic_power_growth_estimates.product_power_bound_logarithmic_power_growth_estimates (w := ceiling_step_count β r) (c := Fintype.card Φ) h_x_le_shift (by linarith only [homogeneous_ideal_mem]) theta_def
      (by linarith only [ha0, homogeneous_ideal_mem, hA₁]) h_ceil_plus_one_le h2h diagonalize_cover_result h_bound_130 n3_upper_bound ceiling_double_bound_2
  have h_pow_bound_3 : 10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ := by
    have := h_x_le_pow (2 * A + 2) (by linarith only [homogeneous_ideal_mem]); linarith only [this, transfer_prop_a, one_le_lambda, lambda_le_bound]
  have linear_bound_log_cubic : ((6 * n + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 :=
    logarithmic_power_growth_estimates.linear_log_cubic_bound (by linarith only [hPL, hB0, h_last_arg_2, h_div_pos_2]) (by linarith only [analytic_coord_subalg]) hrn hG''
  refine ⟨h₀, Fintype.card Φ * N₂ * N₃ * N₄, 6 * n, card_lower_bound_2, h_grid_bound_2, h_pow_bound_3, linear_bound_log_cubic, fun w sc h h_house_bound_10 quadratic_form_real_part_nonnegativity => ?_⟩
  subst quadratic_form_real_part_nonnegativity
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith only [h_sc_lower_bound])).trans h_house_bound_10.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith only [norm_le_one_2]
  have hb₀ : (2 : ℝ) ≤ A₁ + 2 := by linarith only [homogeneous_ideal_mem, hA₁]
  have h_a1_plus_two_le_b : A₁ + 2 ≤ b := by linarith only [ha0, homogeneous_ideal_mem, hA₁]
  have hab : a ≤ b := by linarith only [le_abs_self a, homogeneous_ideal_mem, hA₁]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) (max h_sieve_cover orbit_separation))
  have hKA : A₁ + 2 ≤ (K : ℝ) * (A₁ + 2) := by nlinarith only [hK1, homogeneous_ideal_mem, hA₁]
  have h_eta_4 : η ≤ x ^ (-((K : ℝ) * (A₁ + 2))) :=
    eta_bound.trans (hmono _ _ (by linarith only [homogeneous_ideal_mem]))
  have hW : (Fintype.card (integral_section_main Φ β r) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) * ((ceiling_step_count β r : ℝ) + 1) := by
    simp only [integral_section_main, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_card_bound_2 : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ x ^ b := by
    rw [hW]; exact logarithmic_power_growth_estimates.card_D_le_S h_x_le_shift diagonalize_cover_result hr1 h_ceil_plus_one_le (by linarith only [homogeneous_ideal_mem, hA₁])
  obtain ⟨hSt, n_cast_ne_zero⟩ := hS (ce := ce) (b₀ := A₁ + 2) (b := b) (a := a) (M := Fintype.card (integral_section_main Φ β r))
    hxS h_house_bound_10 hn hn' hb₀ h_a1_plus_two_le_b hab hη h_eta_4 h_card_bound_2
  obtain ⟨h_omega_tends_zero, heF, height_product_bound, h_obtain_4, h_lo_bounded, h_infimum_bound_2, h_matrix_eq, h_decomposition_prop_2, matroid_iso, h_last_component_46⟩ :=
    hF' hx1 (diophantine_sieve_existence.partial_rref_form.mono hx1 hcF le_rfl le_rfl hSt)
  have hn1 : 1 ≤ sc.n := by exact_mod_cast (show (1 : ℝ) ≤ sc.n by linarith only [h_n_ge_four])
  set k₀ : ℤ := ⌊Real.log (x ^ (-A₁)) / η⌋ with h_k0_def
  set M₀ : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_continuous_bound
  set δ' : ℝ := x ^ (-(A₁ / 4)) with h_delta_prime_bound
  refine ⟨?_, fun E D R o ν U δ δ₁ w_real S ζ h_e_eq_zero hE hD hR ho hν hU hU' hδ hδ₁ hζ h_nhds_within_witness h_last_intro_2 => ?_⟩
  · exact logarithmic_power_growth_estimates.logarithmic_inequality_bound hrn h_n_ge_four h_sc_lower_bound (Real.log_le_log (by linarith only [h_sc_lower_bound]) height_product_bound) hcg.le hSt.log_bound_31
  set max_val_x : ℝ := max w_real 0 with w_max_zero
  obtain ⟨S', hS'⟩ := spectral_character_approximation.Base.weight_structure_sieve_construction_estimates.mono S hD hR ho hν le_rfl le_rfl hδ hδ₁ le_rfl le_rfl
  have witt_congruence : corner_distance_structure S'.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (max_val_x * Real.sqrt M₀) := by
    rw [hS']
    intro X hX
    exact (h_last_intro_2 X hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have h_cc_nonzero : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη
  have h_nonvanishing_11 : η ≤ x⁻¹ := by
    refine eta_bound.trans ?_
    rw [← Real.rpow_neg_one]
    exact hmono _ _ (by linarith only [hKA, homogeneous_ideal_mem, hA₁])
  have inv_in_set_2 : x⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith only [h_x_le_shift])
  have eta_le_one : η ≤ 1 := by linarith only [h_nonvanishing_11, inv_in_set_2]
  have h_vanishing : η ≤ β / 100 := by
    have h1 : 100 / β ≤ x := le_trans (div_le_div_of_nonneg_right (by norm_num) hβ.le) (rank_exp_bound.trans lambda_le_bound)
    have h2 : x⁻¹ ≤ (100 / β)⁻¹ := inv_anti₀ (div_pos (by norm_num) hβ) h1
    rw [inv_div] at h2; exact h_nonvanishing_11.trans h2
  have h_rprime_le_card : 1 ≤ r := by
    have h1 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos h_basis_ext (by linarith only [h_n_ge_four])) r_lower_bound
    have : 0 < r := by exact_mod_cast h1
    omega
  have h_k_nonpos : k₀ ≤ 0 := by
    apply Int.floor_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ h_cc_nonzero.le
    rw [Real.log_rpow hx0]; nlinarith only [l_pos, homogeneous_ideal_mem, hA₁]
  have automorphic_axioms : main_sieve_estimate.large_params_struct h η β r k₀ := ⟨height_bound_with_discriminant_height_and_lattice_definitions, hβ, by linarith only [beta_le_one_500], h_cc_nonzero, h_vanishing, h_rprime_le_card, h_k_nonpos⟩
  have hxA : x ≤ x ^ (A₁ + 2) := h_x_le_pow _ (by linarith only [homogeneous_ideal_mem, hA₁])
  have h_sq_pow_bound : x ^ 2 ≤ x ^ (A₁ + 2) := hpn 2 _ (by push_cast; linarith only [homogeneous_ideal_mem, hA₁])
  have ceiling_step_le_pow : (ceiling_step_count β r : ℝ) ≤ x ^ (A₁ + 2) := by linarith only [h_ceil_plus_one_le, h_sq_pow_bound]
  have h_inv_beta_le_pow : 1 / β ≤ x ^ (A₁ + 2) := by
    have : 1 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, rank_exp_bound, lambda_le_bound, hxA]
  have h_exp_bound_32 : Real.exp (-(k₀ * η)) ≤ x ^ (A₁ + 2) :=
    log_and_power_bounds.exp_floor_log_bound (by linarith only [h_x_le_shift]) (by linarith only [homogeneous_ideal_mem, hA₁]) h_cc_nonzero eta_le_one
  have h_m0_eq : (M₀ : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [h_continuous_bound]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_m0_ge_one : (1 : ℝ) ≤ M₀ := by
    have h1 : (1 : ℝ) ≤ Fintype.card Φ := by exact_mod_cast Fintype.card_pos (α := Φ)
    rw [h_m0_eq]; nlinarith only [h1, Nat.cast_nonneg (α := ℝ) r]
  have w_le_mul : (M₀ : ℝ) ≤ x ^ |a| * (2 * x) := by
    rw [h_m0_eq]; exact mul_le_mul diagonalize_cover_result hr1 (by positivity) (hxr _)
  have h_sqrt_le_theta : x * Real.sqrt M₀ ≤ Θ := logarithmic_power_growth_estimates.sqrt_power_bound h_x_le_shift h_m0_ge_one w_le_mul (by linarith only [homogeneous_ideal_mem, hA₁])
  have h_eighth_power_identity : (eq : ℝ) ≤ x ^ 2 := logarithmic_power_growth_estimates.cubic_log_power_bound (by linarith only [analytic_coord_subalg]) block_decomp_2 (Nat.cast_nonneg _) hnx heq'
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have q_ne_zero_5 : (eq : ℝ) * Real.log 2 ≤ x ^ 2 :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) h_log_two_nonneg).trans h_eighth_power_identity
  have h_log_bound_134 : (eq : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) := q_ne_zero_5.trans h_sq_pow_bound
  have delta_small : δ' ≤ 1 / 100 := logarithmic_power_growth_estimates.negative_power_small (by linarith only [h_x_le_shift]) (by linarith only [homogeneous_ideal_mem, hA₁])
  have h_le_one : max_val_x ≤ 1 := by
    have hnr : (sc.n : ℝ) ^ (-3 : ℝ) ≤ 1 / 100 := logarithmic_power_growth_estimates.negative_power_small (by linarith only [h_n_ge_four]) (by norm_num)
    have hx3 : x ^ (-(A₁ / 3)) ≤ 1 / 100 := logarithmic_power_growth_estimates.negative_power_small (by linarith only [h_x_le_shift]) (by linarith only [homogeneous_ideal_mem, hA₁])
    exact max_le (by linarith only [h_nhds_within_witness, hnr, hx3]) zero_le_one
  have wt_nonneg : ∀ α, 0 ≤ grid_function_type.wt (local_embedding α) η r 0 ⌈Real.log 1.9 / η⌉ := fun α => main_existence_framework.weight_nonneg_counting_estimate_sieve _ h_cc_nonzero.le _ _ _
  have b_le_sum_weights := logarithmic_power_growth_estimates.sum_weight_bound_main_existence_framework_2 local_embedding (fun α j k => (S.weight_bound α j k).trans (weighted_integral_smul_bounds.kernel_bounded_by_one_step_function_properties_3 _ _ _ _ _ _))
    (c := 1.9) h_cc_nonzero eta_le_one (by norm_num) (by norm_num) (h_finrank_sum.trans hnx)
  have hS0 : 0 ≤ ∑ α, grid_function_type.wt (local_embedding α) η r 0 ⌈Real.log 1.9 / η⌉ := Finset.sum_nonneg fun α _ => wt_nonneg α
  have hc_quotient : 5 + 2 * h_param_2 ≤ x := by linarith only [card_le_three_2, lambda_le_bound, hB0, h_nonneg_c_prime, ha0, h_intro_4, homogeneous_ideal_mem, h_last_arg_2]
  have h_bound_x : 5 + 2 * CP ≤ x := by linarith only [card_le_three_2, lambda_le_bound, hB0, h_nonneg_c_prime, ha0, h_intro_4, homogeneous_ideal_mem, h_last_arg_2]
  have h_nonneg_expr_4 : 0 ≤ h * (∑ α, grid_function_type.wt (local_embedding α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      h_param_2 * h * M₀ * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le hS0) (by positivity))
      (mul_nonneg (mul_nonneg (mul_nonneg h_last_arg_2.le height_bound_with_discriminant_height_and_lattice_definitions.le) (Nat.cast_nonneg _)) (by positivity))
  have h_sum_bound_34 : h * (∑ α, grid_function_type.wt (local_embedding α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      h_param_2 * h * M₀ * (E + sc.n ^ 2) ≤ h * Θ := by
    exact bounded_bilinear_inequality.log_product_le_pow hx1 height_bound_with_discriminant_height_and_lattice_definitions.le h_last_arg_2.le hS0 b_le_sum_weights w_le_mul (by positivity) q_ne_zero_5 h_e_eq_zero hE hnx hc_quotient
      (logarithmic_power_growth_estimates.six_times_power_le_power h_x_le_shift (by linarith only [homogeneous_ideal_mem, hA₁]))
  obtain ⟨h_first_ineq, field_equivariance, third_inequality⟩ := three_inequalities_from_log_bounds.exponential_product_inequalities (Y := sc.Y) (w := ceiling_step_count β r) hβ h_last_arg_2 hPL analytic_coord_subalg hn1 hrn h_right_ne_zero
    hG'' heq h_ineq_3 h_diff_bound_2 h_house_bound_10.log_y_bound_4
  have h_eq_bound : eq₁ - 3 * ceiling_step_count β r - 9 * sc.n ≤ eq := (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans h_ineq_3)
  obtain ⟨h_first_component_2, h_second_component_13, h_inequality_chain, h_inequality_chain_2⟩ := multi_inequality_chain.multi_inequality_chain_2 (A₁ := A₁) (h₁ := (K : ℝ) * (A₁ + 2) + 20 * A + 20)
    (CP := CP) (w_real := max_val_x) (eq := eq) (eA := eq₁ - 3 * ceiling_step_count β r - 9 * sc.n) homogeneous_ideal_mem hA₁
    (by nlinarith only [hKA, homogeneous_ideal_mem, hA₁]) (by nlinarith only [hKA, homogeneous_ideal_mem, hA₁]) h_intro_4 h_x_le_shift h_cc_nonzero eta_bound hn1 hnx l_pos block_decomp_2
    (hypothesis_ref_2.trans hn) heq' h_eq_bound transfer_prop_a h2h (le_max_right _ _)
    (max_le h_nhds_within_witness (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hxr _)))
  obtain ⟨hp_applied⟩ := hP' (witt_vector_root_data := x ^ (A₁ + 2)) (Θ := Θ) (k₀ := k₀) hx1
    (diophantine_sieve_existence.partial_rref_form.mono hx1 next_witness w_lower_bound_p le_rfl hSt) automorphic_axioms ceiling_step_le_pow h_inv_beta_le_pow h_exp_bound_32 S' ζ hζ witt_congruence hU hU'
    (by positivity) h_sqrt_le_theta (Real.rpow_nonneg (by linarith only [h_sc_lower_bound]) _) le_rfl hrn h_log_bound_134
    (Real.rpow_nonneg hx0.le _) delta_small (Real.rpow_nonneg hx0.le _) delta_small (le_max_right _ _) h_le_one h_e_eq_zero hE
    h_nonneg_expr_4 h_sum_bound_34 le_rfl (Real.sqrt_nonneg _) le_rfl h_ineq_3 h_diff_bound_2 h_first_ineq h_first_component_2
  set eA : ℕ := eq₁ - 3 * ceiling_step_count β r - 9 * sc.n with h_result_13
  have card_product_eq_3 : (Fintype.card (integral_section_main Φ β r × Fin N₂) : ℝ) = Fintype.card (integral_section_main Φ β r) * N₂ := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have forall_approx_cond_d : (Fintype.card (integral_section_main Φ β r × Fin N₂) : ℝ) ≤ 2 * Θ ^ 451 := by
    rw [card_product_eq_3]
    calc (Fintype.card (integral_section_main Φ β r) : ℝ) * N₂ ≤ Θ * (2 * Θ ^ 450) :=
          mul_le_mul h_card_bound_2 h_bound_130 (Nat.cast_nonneg _) h_nonneg_13
      _ = 2 * Θ ^ 451 := by ring
  have h_one_le_ceil : 1 ≤ N₂ := Nat.ceil_pos.mpr (pow_pos busemann_bundle_factor _)
  have h_ceil_bound_6 : (Θ ^ 2100) ^ 300 ≤ N₃ := Nat.le_ceil _
  have ceil_power_bound : (Θ ^ 2100) ^ 700 ≤ N₄ := Nat.le_ceil _
  have pow_bound : 2 * Θ ^ 451 ≤ Θ ^ 452 := by
    rw [pow_succ]; nlinarith only [h_theta_lower_bound, pow_nonneg h_nonneg_13 451]
  have h_card_bound_32 : (Fintype.card (integral_section_main Φ β r × Fin N₂) : ℝ) ≤ Θ ^ 2100 :=
    forall_approx_cond_d.trans (pow_bound.trans (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)))
  have partial_rref_form_4 : diophantine_sieve_existence.partial_rref_form ce supported_by_K_only orbit_separation B x (x ^ (A₁ + 2)) (Θ ^ 2100) sc h η
      (Fintype.card (integral_section_main Φ β r × Fin N₂)) :=
    diophantine_sieve_existence.partial_rref_form.pow hx1 (by norm_num) h_card_bound_32 (diophantine_sieve_existence.partial_rref_form.mono hx1 supported_by_k_3 h_le_k_2 le_rfl hSt)
  have h_ea_le_sq : (eA : ℝ) ≤ x ^ 2 := (by exact_mod_cast h_eq_bound : (eA : ℝ) ≤ eq).trans h_eighth_power_identity
  obtain ⟨consistent_sum, h_consistent_sum⟩ := logarithmic_power_growth_estimates.power_two_thousand_bound (b := b) h_x_le_shift (by linarith only [homogeneous_ideal_mem]) (by linarith only [ha0, homogeneous_ideal_mem, hA₁])
    h2h transfer_prop_a (h_finrank_sum.trans hnx) h_ea_le_sq
  have h_one_le_l_3 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (mul_pos height_bound_with_discriminant_height_and_lattice_definitions (by linarith only [h_sc_lower_bound]))]
    nlinarith only [Real.exp_one_lt_d9, norm_le_one_2, h_sc_lower_bound]
  have log_bound_40 : 100 * ((h₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
    log_and_power_bounds.quadratic_bound_in_l from_membership homogeneous_ideal_mem (by linarith only [analytic_coord_subalg]) h_one_le_l_3 n_cast_ne_zero
  have n3_upper_bound_2 : (N₃ : ℝ) ≤ (Θ ^ 2100) ^ 301 := by
    have hY : 2 ≤ Θ ^ 2100 := le_trans (by linarith only [h_theta_lower_bound]) (le_self_pow₀ h_defect_lower_bound (by norm_num))
    rw [pow_succ]; nlinarith only [n3_upper_bound, hY, pow_nonneg (pow_nonneg h_nonneg_13 2100) 300]
  obtain ⟨h_analytic_bounds, h_second_component_16, analytic_bound_2⟩ := analytic_bounds_for_main_estimate.analytic_bounds_for_main_estimate_2 h_theta_lower_bound h_sc_lower_bound (Nat.le_add_left _ _) matroid_iso n3_upper_bound ceiling_double_bound_2
  have h_log_sq_bound : (100 * Real.log sc.T) ^ 2 ≤ sc.n :=
    log_and_power_bounds.base_log_T_leq_log_hT h_sc_lower_bound height_product_bound (by linarith only [analytic_coord_subalg]) homogeneous_ideal_mem n_cast_ne_zero
  have h_log_bound_36 : (eA : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) :=
    (mul_le_mul_of_nonneg_right h_ea_le_sq (Real.log_nonneg (by norm_num))).trans
      ((mul_le_of_le_one_right (by positivity) h_log_two_nonneg).trans h_sq_pow_bound)
  have place_positive : ∀ p : integral_section_main Φ β r × Fin N₂, 0 ≤ grid_function_type.wt (compute_shifted_sequence (β := β) h η p.1) η r 0 (subexponential_matrix.log_threshold_exponent η) :=
    fun p => main_existence_framework.weight_nonneg_counting_estimate_sieve _ h_cc_nonzero.le _ _ _
  have h_coeff_ne_zero_2 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => place_positive p
  have compatible_subring := logarithmic_power_growth_estimates.sum_weight_bound_main_existence_framework_2 (fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1)
    (fun p j k => (bounded_index_compression.property_via_bounded_index_compression_2 height_bound_with_discriminant_height_and_lattice_definitions h_cc_nonzero hβ (by linarith only [beta_le_one_500]) h_rprime_le_card h_k_nonpos p.1).2.1 j k)
    (c := 1.8) h_cc_nonzero eta_le_one (by norm_num) (by norm_num) (h_finrank_sum.trans hnx)
  have h_log_nonneg_56 : (0 : ℝ) ≤ (eA : ℝ) * Real.log 2 := by positivity
  have h_coeff_bounded : (eA : ℝ) * Real.log 2 ≤ x ^ 2 := (mul_le_of_le_one_right (Nat.cast_nonneg _) h_log_two_nonneg).trans h_ea_le_sq
  have shifted_seq_weight_sum : h * (∑ p : integral_section_main Φ β r × Fin N₂, grid_function_type.wt (compute_shifted_sequence (β := β) h η p.1) η r 0 (subexponential_matrix.log_threshold_exponent η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (integral_section_main Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * Θ ^ 2100 := by
    refine bounded_bilinear_inequality.log_product_le_pow hx1 height_bound_with_discriminant_height_and_lattice_definitions.le (by linarith only [h_intro_4]) h_coeff_ne_zero_2 compatible_subring forall_approx_cond_d h_log_nonneg_56 h_coeff_bounded h_e_eq_zero hE hnx h_bound_x ?_
    have h4 : x ^ 4 ≤ Θ := hpn 4 _ (by push_cast; linarith only [ha0, homogeneous_ideal_mem, hA₁])
    calc 2 * Θ ^ 451 * x ^ 4 ≤ 2 * Θ ^ 451 * Θ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * Θ ^ 452 := by ring
      _ ≤ Θ ^ 453 := by rw [pow_succ Θ 452]; nlinarith only [h_theta_lower_bound, pow_nonneg h_nonneg_13 452]
      _ ≤ Θ ^ 2100 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have h_sum_nonneg_7 : 0 ≤ h * (∑ p : integral_section_main Φ β r × Fin N₂, grid_function_type.wt (compute_shifted_sequence (β := β) h η p.1) η r 0 (subexponential_matrix.log_threshold_exponent η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (integral_section_main Φ β r × Fin N₂) * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le h_coeff_ne_zero_2) h_log_nonneg_56)
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [h_intro_4]) height_bound_with_discriminant_height_and_lattice_definitions.le) (Nat.cast_nonneg _)) (by positivity))
  have nonneg_power_sum : 0 ≤ Θ ^ 300 * (sc.T ^ (-(13 / 20 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) :=
    mul_nonneg (pow_nonneg h_nonneg_13 _) (add_nonneg (Real.rpow_nonneg (by linarith only [h_sc_lower_bound]) _)
      (Real.rpow_nonneg (by linarith only [h_sc_lower_bound]) _))
  have cp_times_nonneg : 0 ≤ CP * (E + sc.n ^ 2) := mul_nonneg (by linarith only [h_intro_4]) (by positivity)
  have weighted_sum_eq_3 : h * (∑ p : integral_section_main Φ β r × Fin N₂, grid_function_type.wt (compute_shifted_sequence (β := β) h η p.1) η r 0 (subexponential_matrix.log_threshold_exponent η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (integral_section_main Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * (∑ p : integral_section_main Φ β r × Fin N₂, grid_function_type.wt (compute_shifted_sequence (β := β) h η p.1) η r 0 (subexponential_matrix.log_threshold_exponent η)) *
      (eA * Real.log 2) + h * Fintype.card (integral_section_main Φ β r × Fin N₂) * (CP * (E + sc.n ^ 2)) :=
    le_of_eq (by ring)
  obtain ⟨hl_applied⟩ := hL' (witt_vector_root_data := x ^ (A₁ + 2)) (Θ := Θ ^ 2100) (k₀ := k₀) (h₀ := h₀) (N₃ := N₃) (N₄ := N₄)
    (h_fiber_stalk_iso := 6 * sc.n) (G' := G') (E₁ := CP * (E + sc.n ^ 2)) hx1 partial_rref_form_4 automorphic_axioms hrn h_one_le_ceil consistent_sum h_consistent_sum log_bound_40
    h_ceil_bound_6 n3_upper_bound_2 ceil_power_bound h_analytic_bounds h_log_sq_bound field_equivariance third_inequality h_log_bound_36 (by omega) (pow_nonneg h_nonneg_13 _) le_rfl h_sum_nonneg_7 shifted_seq_weight_sum
    nonneg_power_sum h_second_component_16 cp_times_nonneg weighted_sum_eq_3 (Real.sqrt_nonneg _) h_second_component_13 h_inequality_chain hp_applied
  have h_tail_bound_4 := logarithmic_power_growth_estimates.truncation_upper_bound (by linarith only [orbit_separation_2]) (by linarith only [h_intro_4]) h_e_eq_zero
    (by linarith only [h_n_ge_four] : (3 : ℝ) ≤ sc.n)
  have sqrt_sum_bound : 2 ^ h₀ * (Real.sqrt (CP * sc.n * (δ' + δ' + Real.sqrt η)) + η) + Real.sqrt (sc.n / 2 ^ h₀) +
      3 * η ≤ x ^ (-A'') := h_inequality_chain_2.trans (hmono _ _ (by linarith only [le_abs_self A'', hA]))
  have h_gap_condition_sieve_2 : subexponential_matrix.total_weight_bound_gap_condition_sieve_construction h η r
      (fun α : Fin (grid_size β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => indexed_integer_sequence_from_grid η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (group_action_orbit_separation * (CP * (E + sc.n ^ 2) + sc.n ^ 2)) ≤
      subexponential_matrix.total_weight_bound_gap_condition_sieve_construction h η r
      (fun α : Fin (grid_size β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => indexed_integer_sequence_from_grid η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (group_action_orbit_separation * (CP + 1) * (E + sc.n ^ 2 * Real.log sc.n)) := by
    unfold subexponential_matrix.total_weight_bound_gap_condition_sieve_construction
    have := mul_le_mul_of_nonneg_left h_tail_bound_4 (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le (Nat.cast_nonneg (Fintype.card
      ((Fin (grid_size β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)))))
    linarith only [this]
  obtain ⟨s', -⟩ := approximation_data_admissible_function_sieve.mono h_gap_condition_sieve_2 le_rfl analytic_bound_2 sqrt_sum_bound hl_applied
  exact ⟨s'⟩

end spectral_character_approximation.main_sieve_estimate.grid_index_bounds

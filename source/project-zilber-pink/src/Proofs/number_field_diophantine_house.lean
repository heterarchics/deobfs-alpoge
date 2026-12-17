module
public import Proofs.norm_coverage_condition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.family_update_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem house_of_rational_integer (m : ℕ) : NumberField.house (((m : 𝓞 L) : L)) = m := by
  have h := NumberField.house_intCast (K := L) (m : ℤ)
  simpa using h

set_option maxHeartbeats 800000 in
theorem number_field_diophantine_approximation_bound {w : main_construction_data_additive_combinatorics_sieve L} {c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (hc : 1 ≤ c₂) {N : ℕ}
    (hN : K.good_norm_condition N) (hY : 1 ≤ sc.Y) :
    ∃ N₁ ρ : ℕ, K.Γ ^ 2 ∣ N ∧ K.Γ ^ 2 ∣ N₁ ∧ K.Γ ^ 2 ∣ ρ ∧ 1 < K.Γ ∧ 0 < N / K.Γ ^ 2 ∧ 0 < N₁ / K.Γ ^ 2 ∧
      N₁ ≤ N ∧ K.weak_norm_condition N₁ ∧ K.weak_norm_condition ρ ∧ K.weak_norm_condition (N / K.Γ ^ 2) ∧
      N / K.Γ ^ 2 * K.Γ ≤ 2 * N₁ ∧ ρ * K.Γ ≤ 2 * N₁ ∧
      (Fintype.card w.D : ℝ) * N₁ / N ≤ sc.τ / 4 ∧
      (Fintype.card w.D : ℝ) * (w.supported_by_K_only * ((w.supported_by_K_only * (prime_ideal_degree p : ℕ)) * (w.supported_by_K_only * Fintype.card w.D * ρ))) / N₁ ≤ sc.τ / 4 ∧
      Real.log (1 + NumberField.house (((K.Γ ^ 2 : ℕ) : 𝓞 L) : L)) ≤ sc.T ^ 2 ∧
      Real.log (1 + w.supported_by_K_only * (prime_ideal_degree p : ℕ)) ≤ sc.T ^ 2 := by
  classical
  obtain ⟨⟨⟨-, term_kzinvj⟩, -, -, h_bound_114, term_sytkvn, -, -, -, -⟩, -⟩ := K.jacobian_u_bound_exp
  have hT := K.T_eq
  have h_is_open_t := K.h_lower_bound_17
  have tau_im_bound : K.scale_params_3.Y = sc.Y := K.h_params_match.2.2.1
  have hn : K.scale_params_3.n = sc.n := K.h_params_match.2.1
  have valuation_subring_integral : K.scale_params_3.T = sc.T := K.h_params_match.2.2.2.1
  obtain ⟨valuation_bound_submodule_2, hdvd, h_norm_convergence, h_n_exists_3⟩ := hN
  rw [tau_im_bound, hn, valuation_subring_integral] at h_norm_convergence
  have h_sc_lower_bound := sc.sc_T_lower_bound
  have analytic_approx_3 : 1 ≤ sc.T := by linarith
  have beta_in_t : sc.T ≤ g.β := (le_self_pow₀ analytic_approx_3 (by omega)).trans h_bound_114
  have h_le_t_2 : r_val ^ 30 ≤ g.β := by rw [← hT]; exact beta_in_t
  have h_le_self_pow_2 : r_val ≤ sc.T := by rw [hT]; exact le_self_pow₀ (by linarith) (by norm_num)
  have prime_factor_result : 0 < g.β := g.beta_pos_x
  have h_beta_lower : 100 ≤ g.β := by linarith
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P0, hP0⟩ := hS
  have h_lo_bounded : sc.lo ≤ sc.Y := (sc.scaled_component_has P0 hP0).1.trans (sc.scaled_component_has P0 hP0).2
  have h_beta_lower_bound : 10000 ≤ g.β * r_val := by
    have h1 : (100 : ℝ) * 100 ≤ g.β * r_val := mul_le_mul h_beta_lower h_is_open_t (by norm_num) (by linarith)
    linarith
  have h_beta_scaled_bound : g.β * r_val ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_le_self_pow_2 prime_factor_result.le
  have h_one_le_beta_2 : 1 ≤ g.β * sc.T := by linarith
  have beta_le_y : g.β * r_val ≤ sc.Y :=
    h_beta_scaled_bound.trans ((le_self_pow₀ h_one_le_beta_2 (by omega)).trans (term_sytkvn.trans h_lo_bounded))
  have h_r_bound_le_qy : 1 ≤ sc.Y := hY
  have h_log_y_eq : Real.log sc.Y ≤ sc.T := by
    have h0 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_r_bound_le_qy
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
    exact (le_mul_of_one_le_left h0 hn1).trans sc.log_bound_13
  have log_beta_bound : Real.log (g.β * r_val) ≤ sc.T :=
    (Real.log_le_log (by linarith) beta_le_y).trans h_log_y_eq
  have field_descent_to_valuation : (g.β * r_val) ^ 3 ≤ (K.Γ : ℝ) := K.cubic_bound_8
  have h_implication_3 : (K.Γ : ℝ) ≤ (g.β * r_val) ^ 4 := K.gamma_bound
  have ten_pow_eighteen_le : g.β ^ 3 * r_val ^ 3 ≤ (K.Γ : ℝ) := by rw [← mul_pow]; exact field_descent_to_valuation
  have h_gamma_lower_bound : 10000 ≤ (K.Γ : ℝ) :=
    h_beta_lower_bound.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans field_descent_to_valuation)
  have norm_pos_2 : 0 < (K.Γ : ℝ) := by linarith
  have gamma_pos_2 : 0 < K.Γ := by exact_mod_cast norm_pos_2
  have h_tau_im_pos := sc.tau_positive
  have h_tau_fixed_2 : 1 ≤ sc.τ * g.β := by
    have h1 := mul_le_mul_of_nonneg_right term_kzinvj prime_factor_result.le
    rwa [inv_mul_cancel₀ prime_factor_result.ne'] at h1
  have h_log_house_eq_2 : g.β ^ 2 * r_val ^ 3 ≤ sc.τ * (K.Γ : ℝ) := by
    calc g.β ^ 2 * r_val ^ 3 ≤ (sc.τ * g.β) * (g.β ^ 2 * r_val ^ 3) :=
          le_mul_of_one_le_left (by positivity) h_tau_fixed_2
      _ = sc.τ * (g.β ^ 3 * r_val ^ 3) := by ring
      _ ≤ sc.τ * (K.Γ : ℝ) := mul_le_mul_of_nonneg_left ten_pow_eighteen_le h_tau_im_pos.le
  have t_pow_bound_3 : 4 ≤ r_val ^ 27 := by
    calc (4 : ℝ) ≤ r_val := by linarith
      _ ≤ r_val ^ 27 := le_self_pow₀ (by linarith) (by norm_num)
  have h_c_le_beta : 4 * r_val ^ 3 ≤ g.β := by
    calc 4 * r_val ^ 3 ≤ r_val ^ 27 * r_val ^ 3 := by gcongr
      _ = r_val ^ 30 := by ring
      _ ≤ g.β := h_le_t_2
  have h_r_prime : g.β ≤ g.β ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_det_norm_lower_bound : 4 * r_val ^ 6 ≤ sc.τ * (K.Γ : ℝ) := by
    calc 4 * r_val ^ 6 = (4 * r_val ^ 3) * r_val ^ 3 := by ring
      _ ≤ g.β * r_val ^ 3 := by gcongr
      _ ≤ g.β ^ 2 * r_val ^ 3 := by gcongr
      _ ≤ sc.τ * (K.Γ : ℝ) := h_log_house_eq_2
  have h_support_ge_100_2 : 100 ≤ w.supported_by_K_only := w.entropy_admissible.hundred
  have h_card_le_bound_3 : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.entropy_admissible.norm_le_total_norm
  have next_witness : w.supported_by_K_only < (prime_ideal_degree p : ℝ) := K.supported_by_k_degree
  have moller_column_decomposition : 1 ≤ Fintype.card w.D := w.card_D_pos
  have hP1 : (1 : ℝ) ≤ (prime_ideal_degree p : ℝ) := by linarith
  have wronskian_vanishing_membership : (prime_ideal_degree p : ℝ) ≤ r_val := (le_self_pow₀ hP1 (by omega)).trans K.valuation_nonneg_pow_valuation_int_part_algebraic_laws
  have h_case : w.supported_by_K_only ≤ r_val := by linarith
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ r_val := by linarith
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  generalize submatrix_from_rows : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF : ℝ) = A at h_norm_convergence
  have hA1 : 1 ≤ A := by
    rw [← submatrix_from_rows]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_r_bound_le_qy) (Real.one_le_rpow h_one_le_beta_2 (Nat.cast_nonneg _))
  have gamma_pow_four_le_n : (K.Γ : ℝ) ^ 4 ≤ N := (le_mul_of_one_le_left (by positivity) hA1).trans h_norm_convergence
  have wronskian_valuation_bounds : (1 : ℝ) ≤ (K.Γ : ℝ) := by linarith
  have power_twelve_bound : (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ wronskian_valuation_bounds (by norm_num)
  have h_iter_lt : (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ wronskian_valuation_bounds (by norm_num)
  have two_le_gamma_sq : (2 : ℝ) ≤ (K.Γ : ℝ) ^ 2 := by
    have h1 : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ wronskian_valuation_bounds (by norm_num)
    linarith
  have h_pos_n : (0 : ℝ) < N := by positivity
  obtain ⟨ev_negation_identity, hq3⟩ : ∃ q : ℕ, q = N / K.Γ ^ 3 := ⟨_, rfl⟩
  obtain ⟨four_arg_typed_product, hq4⟩ : ∃ q : ℕ, q = N / K.Γ ^ 4 := ⟨_, rfl⟩
  have g_inverse_lipschitz : (K.Γ : ℝ) ^ 3 * ev_negation_identity + ((N % K.Γ ^ 3 : ℕ) : ℝ) = N := by
    rw [hq3]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 3)
  have ad_J_is_idempotent_cubed : ((N % K.Γ ^ 3 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 3 := by
    exact_mod_cast Nat.mod_lt N (pow_pos gamma_pos_2 3)
  have eventually_property_c_at_top : (K.Γ : ℝ) ^ 4 * four_arg_typed_product + ((N % K.Γ ^ 4 : ℕ) : ℝ) = N := by
    rw [hq4]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 4)
  have galois_division_valuation : ((N % K.Γ ^ 4 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 4 := by
    exact_mod_cast Nat.mod_lt N (pow_pos gamma_pos_2 4)
  have minimum_exponential_sum_implies_zero_derivative : (0 : ℝ) ≤ ((N % K.Γ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have fin24_to_fin4_integer_table : (0 : ℝ) ≤ ((N % K.Γ ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_product_ge_one_2 : (1 : ℝ) ≤ four_arg_typed_product := by
    have h1 : (0 : ℝ) < four_arg_typed_product := by
      by_contra h
      have h0 : (four_arg_typed_product : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      rw [h0] at eventually_property_c_at_top
      linarith
    have h2 : 0 < four_arg_typed_product := by exact_mod_cast h1
    exact_mod_cast h2
  have h_one_le_n : ((K.Γ ^ 2 * (ev_negation_identity + 1) : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1) := by push_cast; ring
  have hρr : ((K.Γ ^ 2 * four_arg_typed_product : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * four_arg_typed_product := by push_cast; ring
  have h_pos_product_4 : (0 : ℝ) < (K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1) := by positivity
  have h_gamma_ring_eq : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1)) = (K.Γ : ℝ) ^ 3 * ev_negation_identity + (K.Γ : ℝ) ^ 3 := by ring
  have h_valuation_bound_10 : (N : ℝ) < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1)) := by
    rw [h_gamma_ring_eq]; linarith
  have padic_val_bound : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1)) ≤ N + (K.Γ : ℝ) ^ 3 := by
    rw [h_gamma_ring_eq]; linarith
  have gamma_cubed_bound : (K.Γ : ℝ) ^ 3 ≤ ((K.Γ : ℝ) - 1) * N := by
    calc (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 3 * (((K.Γ : ℝ) - 1) * (K.Γ : ℝ)) :=
          le_mul_of_one_le_right (by positivity)
            (by have h1 := mul_le_mul (by linarith : (1 : ℝ) ≤ (K.Γ : ℝ) - 1) wronskian_valuation_bounds (by norm_num) (by linarith)
                linarith)
      _ = ((K.Γ : ℝ) - 1) * (K.Γ : ℝ) ^ 4 := by ring
      _ ≤ ((K.Γ : ℝ) - 1) * N := mul_le_mul_of_nonneg_left gamma_pow_four_le_n (by linarith)
  have h_dvd_self : (K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1) ≤ N := by
    refine le_of_mul_le_mul_left ?_ norm_pos_2
    have h1 : ((K.Γ : ℝ) - 1) * N = (K.Γ : ℝ) * N - N := by ring
    linarith
  have rho_lower_bound : (K.Γ : ℝ) ^ 2 * four_arg_typed_product * (K.Γ : ℝ) < (K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1) := by
    refine lt_of_mul_lt_mul_left ?_ norm_pos_2.le
    have h1 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * four_arg_typed_product * (K.Γ : ℝ)) = (K.Γ : ℝ) ^ 4 * four_arg_typed_product := by ring
    rw [h1]; linarith
  have h_nonneg_10 : (0 : ℝ) ≤ four_arg_typed_product := Nat.cast_nonneg _
  have h_rho_le_wide_d : (K.Γ : ℝ) ^ 2 * four_arg_typed_product ≤ N := by
    have h1 := mul_le_mul_of_nonneg_right power_twelve_bound h_nonneg_10
    linarith
  have h_choice_10 : A ≤ (K.Γ : ℝ) ^ 2 * four_arg_typed_product := by
    have h1 : A < four_arg_typed_product + 1 := by
      by_contra h
      have h2 : (four_arg_typed_product : ℝ) + 1 ≤ A := not_lt.1 h
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_pos norm_pos_2 4).le
      have h4 : ((four_arg_typed_product : ℝ) + 1) * (K.Γ : ℝ) ^ 4 = (K.Γ : ℝ) ^ 4 * four_arg_typed_product + (K.Γ : ℝ) ^ 4 := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_right two_le_gamma_sq h_nonneg_10
    linarith
  have h_div_le_one_2 : A ≤ (K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1) := by
    have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := by linarith
    have h1 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) < (K.Γ : ℝ) ^ 3 * ((ev_negation_identity : ℝ) + 1) := by
      have h2 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) = A * (K.Γ : ℝ) ^ 4 := by ring
      have h3 : (K.Γ : ℝ) ^ 3 * ((ev_negation_identity : ℝ) + 1) = (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1)) := by ring
      rw [h2, h3]; linarith
    have h4 : A * (K.Γ : ℝ) < (ev_negation_identity : ℝ) + 1 := lt_of_mul_lt_mul_left h1 (by positivity)
    have h5 : A ≤ A * (K.Γ : ℝ) := le_mul_of_one_le_right h_poly_coeff_nonneg wronskian_valuation_bounds
    have reduction_coordinate_height_dichotomy : (ev_negation_identity : ℝ) + 1 ≤ (K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have nat_div_cast_eq : ((N / K.Γ ^ 2 : ℕ) : ℝ) = N / (K.Γ : ℝ) ^ 2 := by
    rw [Nat.cast_div hdvd (by positivity)]; push_cast; ring
  have h_family_bound : (K.Γ : ℝ) ^ 2 * (N / (K.Γ : ℝ) ^ 2) = N := by field_simp
  have depth_bound_hypothesis : ∀ M : ℕ, 0 < M → A ≤ (M : ℝ) → M ≤ N → K.weak_norm_condition M := by
    intro M hM h_extra_26 hMN
    unfold field_data_structure_main_existence_theorem.weak_norm_condition
    refine ⟨hM.ne', ?_, ?_⟩
    · rw [tau_im_bound, hn, valuation_subring_integral, submatrix_from_rows]; exact h_extra_26
    · have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      have h_m_le_n : (M : ℝ) ≤ N := by exact_mod_cast hMN
      calc (Fintype.card w.D : ℝ) * Real.log M ≤ Fintype.card w.D * Real.log N :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hMr h_m_le_n) moller_character_formula
        _ ≤ r_val := h_n_exists_3
  have h_upper_bound_3 : K.Γ ^ 2 * (ev_negation_identity + 1) ≤ N := by
    have h1 : ((K.Γ ^ 2 * (ev_negation_identity + 1) : ℕ) : ℝ) ≤ N := by rw [h_one_le_n]; exact h_dvd_self
    exact_mod_cast h1
  have gamma_sq_prod_le_n : K.Γ ^ 2 * four_arg_typed_product ≤ N := by
    have h1 : ((K.Γ ^ 2 * four_arg_typed_product : ℕ) : ℝ) ≤ N := by rw [hρr]; exact h_rho_le_wide_d
    exact_mod_cast h1
  have hs0 : 0 < N / K.Γ ^ 2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero valuation_bound_submodule_2) hdvd) (pow_pos gamma_pos_2 2)
  refine ⟨K.Γ ^ 2 * (ev_negation_identity + 1), K.Γ ^ 2 * four_arg_typed_product, hdvd, dvd_mul_right _ _, dvd_mul_right _ _, ?_, hs0, ?_, h_upper_bound_3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) < K.Γ by linarith)
  · rw [Nat.mul_div_cancel_left _ (pow_pos gamma_pos_2 2)]; omega
  · refine depth_bound_hypothesis _ (Nat.mul_pos (pow_pos gamma_pos_2 2) (Nat.succ_pos _)) ?_ h_upper_bound_3
    rw [h_one_le_n]; exact h_div_le_one_2
  · refine depth_bound_hypothesis _ ?_ ?_ gamma_sq_prod_le_n
    · have h1 : (0 : ℝ) < ((K.Γ ^ 2 * four_arg_typed_product : ℕ) : ℝ) := by rw [hρr]; positivity
      exact_mod_cast h1
    · rw [hρr]; exact h_choice_10
  · refine depth_bound_hypothesis _ hs0 ?_ (Nat.div_le_self _ _)
    rw [nat_div_cast_eq]
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left power_twelve_bound (by linarith : (0 : ℝ) ≤ A)
    linarith
  · have h1 : ((N / K.Γ ^ 2 : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (ev_negation_identity + 1) : ℕ) : ℝ) := by
      rw [nat_div_cast_eq, h_one_le_n]
      have h2 : (N : ℝ) / (K.Γ : ℝ) ^ 2 * (K.Γ : ℝ) = N / (K.Γ : ℝ) := by field_simp
      rw [h2, div_le_iff₀ norm_pos_2]
      have h3 : 2 * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1)) * (K.Γ : ℝ) =
          (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1)) + (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1)) := by ring
      have h4 : 0 < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1)) := by positivity
      linarith
    exact_mod_cast h1
  · have h1 : ((K.Γ ^ 2 * four_arg_typed_product : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (ev_negation_identity + 1) : ℕ) : ℝ) := by
      rw [hρr, h_one_le_n]; linarith
    exact_mod_cast h1
  · rw [h_one_le_n, div_le_iff₀ h_pos_n]
    have z_sub_x_ne_zero : 8 * (Fintype.card w.D : ℝ) ≤ sc.τ * (K.Γ : ℝ) := by
      have eval_sum_result : (2 : ℝ) ≤ r_val ^ 5 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have h_sub_ne_zero : 8 * r_val ≤ 4 * r_val ^ 6 := by
        have hd_one_one := mul_le_mul_of_nonneg_left eval_sum_result (by linarith : (0 : ℝ) ≤ r_val)
        have h12 : r_val * r_val ^ 5 = r_val ^ 6 := by ring
        linarith
      linarith
    refine le_of_mul_le_mul_left ?_ norm_pos_2
    calc (K.Γ : ℝ) * ((Fintype.card w.D : ℝ) * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1)))
        = (Fintype.card w.D : ℝ) * ((K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1))) := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (2 * N) :=
          mul_le_mul_of_nonneg_left (by linarith) moller_character_formula
      _ = (8 * (Fintype.card w.D : ℝ)) * N / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * N / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * N) := by ring
  · rw [hρr, h_one_le_n, div_le_iff₀ h_pos_product_4]
    have hnum : (Fintype.card w.D : ℝ) * (w.supported_by_K_only * ((w.supported_by_K_only * (prime_ideal_degree p : ℕ)) *
        (w.supported_by_K_only * Fintype.card w.D * ((K.Γ : ℝ) ^ 2 * four_arg_typed_product)))) =
        ((Fintype.card w.D : ℝ) * Fintype.card w.D * w.supported_by_K_only ^ 3 * (prime_ideal_degree p : ℕ)) * ((K.Γ : ℝ) ^ 2 * four_arg_typed_product) := by
      ring
    have h_deg : (Fintype.card w.D : ℝ) * Fintype.card w.D * w.supported_by_K_only ^ 3 * (prime_ideal_degree p : ℕ) ≤ r_val ^ 6 := by
      have iterated_deriv_eq : (Fintype.card w.D : ℝ) * Fintype.card w.D ≤ r_val * r_val :=
        mul_le_mul h_moller_2 h_moller_2 moller_character_formula (by linarith)
      have hc3 : w.supported_by_K_only ^ 3 ≤ r_val ^ 3 := pow_le_pow_left₀ (by linarith) h_case 3
      calc (Fintype.card w.D : ℝ) * Fintype.card w.D * w.supported_by_K_only ^ 3 * (prime_ideal_degree p : ℕ)
          ≤ r_val * r_val * r_val ^ 3 * r_val :=
            mul_le_mul (mul_le_mul iterated_deriv_eq hc3 (by positivity) (by positivity)) wronskian_vanishing_membership (by positivity)
              (by positivity)
        _ = r_val ^ 6 := by ring
    rw [hnum]
    have h_delta_bound_3 : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2 * four_arg_typed_product := by positivity
    refine le_of_mul_le_mul_left ?_ norm_pos_2
    calc (K.Γ : ℝ) * (((Fintype.card w.D : ℝ) * Fintype.card w.D * w.supported_by_K_only ^ 3 * (prime_ideal_degree p : ℕ)) *
          ((K.Γ : ℝ) ^ 2 * four_arg_typed_product))
        ≤ (K.Γ : ℝ) * (r_val ^ 6 * ((K.Γ : ℝ) ^ 2 * four_arg_typed_product)) := by gcongr
      _ = r_val ^ 6 * ((K.Γ : ℝ) ^ 2 * four_arg_typed_product * (K.Γ : ℝ)) := by ring
      _ ≤ r_val ^ 6 * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1)) := by gcongr
      _ = (4 * r_val ^ 6) * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1)) / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1)) / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * ((K.Γ : ℝ) ^ 2 * (ev_negation_identity + 1))) := by ring
  · rw [house_of_rational_integer]
    push_cast
    have h1 : 1 + (K.Γ : ℝ) ^ 2 ≤ (g.β * r_val) ^ 12 := by
      calc 1 + (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 3 := by
            have h2 := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ (K.Γ : ℝ)) (by positivity : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2)
            have h3 : (K.Γ : ℝ) * (K.Γ : ℝ) ^ 2 = (K.Γ : ℝ) ^ 3 := by ring
            linarith
        _ ≤ ((g.β * r_val) ^ 4) ^ 3 := pow_le_pow_left₀ norm_pos_2.le h_implication_3 3
        _ = (g.β * r_val) ^ 12 := by ring
    calc Real.log (1 + (K.Γ : ℝ) ^ 2) ≤ Real.log ((g.β * r_val) ^ 12) := Real.log_le_log (by positivity) h1
      _ = 12 * Real.log (g.β * r_val) := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring
  · have h1 : 1 + w.supported_by_K_only * (prime_ideal_degree p : ℕ) ≤ (g.β * r_val) ^ 2 := by
      have h2 : w.supported_by_K_only * (prime_ideal_degree p : ℕ) ≤ r_val * r_val := mul_le_mul h_case wronskian_vanishing_membership (by linarith) (by linarith)
      have h3 : (2 : ℝ) * (r_val * r_val) ≤ (g.β * r_val) ^ 2 := by
        have h4 : (g.β * r_val) ^ 2 = (g.β * g.β) * (r_val * r_val) := by ring
        rw [h4]
        have reduction_coordinate_height_dichotomy : (2 : ℝ) ≤ g.β * g.β := by
          have h7 := mul_le_mul h_beta_lower h_beta_lower (by norm_num) (by linarith)
          linarith
        exact mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (by positivity)
      have h5 : (1 : ℝ) ≤ r_val * r_val := by
        have h7 := mul_le_mul h_is_open_t h_is_open_t (by norm_num) (by linarith)
        linarith
      linarith
    calc Real.log (1 + w.supported_by_K_only * (prime_ideal_degree p : ℕ)) ≤ Real.log ((g.β * r_val) ^ 2) :=
          Real.log_le_log (by have h2 : 0 ≤ w.supported_by_K_only * (prime_ideal_degree p : ℕ) := mul_nonneg (by linarith) (by linarith); linarith) h1
      _ = 2 * Real.log (g.β * r_val) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.family_update_independence

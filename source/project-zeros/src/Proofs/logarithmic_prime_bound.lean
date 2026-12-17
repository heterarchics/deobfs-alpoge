module
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.monotone_omega_sieve
public import Proofs.exponential_approximation
public import Proofs.log_pow_linear_bound
public import Proofs.sieve_product_bounds
public import Proofs.additive_combinatorics_sieve_3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

set_option maxHeartbeats 800000 in
theorem logarithmic_bound_existence_additive_combinatorics_sieve (c c' pi_form_sum cH : ℕ) (hc : 1 ≤ c) :
    ∃ D : ℝ, ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∃ P : large_parameter_structure_additive_combinatorics_sieve c c' pi_form_sum cH m, P.ℓ ≤ D * Real.log m := by
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = c + c' + 3 := ⟨_, rfl⟩
  obtain ⟨block_count_from_fintype, h_ball_bound_3⟩ : ∃ n : ℕ, n = 2 * a + 6 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c' + pi_form_sum + 1 := ⟨_, rfl⟩
  obtain ⟨h_b_le_power, h_nonneg_5⟩ : ∃ n : ℕ, n = 4 * (A + 1) + A * cH + c' * pi_form_sum + c' + pi_form_sum := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (h_b_le_power + A) * (c' + pi_form_sum + cH) := ⟨_, rfl⟩
  obtain ⟨derivation_wronskian_galois_invariance, hBg⟩ : ∃ n : ℕ, n = W + h_b_le_power + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ n : ℕ, n = A * cH + A := ⟨_, rfl⟩
  obtain ⟨polarization_compatibility_structure, hb_ne_zero⟩ : ∃ n : ℕ, n = (derivation_wronskian_galois_invariance + A) * 20 + Z + 1 := ⟨_, rfl⟩
  obtain ⟨rational_cast_linear_maps, h_le_submodule⟩ : ∃ n : ℕ, n = polarization_compatibility_structure + 1 + W := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ n : ℕ, n = block_count_from_fintype * rational_cast_linear_maps := ⟨_, rfl⟩
  obtain ⟨b, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ : ∃ n : ℕ, n = block_count_from_fintype * W := ⟨_, rfl⟩
  obtain ⟨bounded_degree_property_approximation_growth_bounds, hKC⟩ : ∃ n : ℕ, n = 4 * M + b + 4 := ⟨_, rfl⟩
  obtain ⟨is_clearable_by_scaling, h_clearable_product⟩ : ∃ n : ℕ, n = block_count_from_fintype * (polarization_compatibility_structure + 1) + bounded_degree_property_approximation_growth_bounds * (a + 1) + M + b + a + 3 := ⟨_, rfl⟩
  have implies_sum_bounds : (h_b_le_power + 1) * c' ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have inv_decomp_hypotheses : (h_b_le_power + 1) * pi_form_sum ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have h_w_plus_one : (h_b_le_power + A) * cH ≤ W := by rw [hW]; exact Nat.mul_le_mul (by omega) (by omega)
  have fintype_count_le_scaling : block_count_from_fintype ≤ is_clearable_by_scaling := le_trans (Nat.le_mul_of_pos_right block_count_from_fintype (by omega : 0 < polarization_compatibility_structure + 1)) (by omega)
  have hA1 : 1 ≤ A := by omega
  obtain ⟨x₀, hx₀⟩ := existence_of_special_omega_bound
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 ((log_pow_le_linear_eventually (is_clearable_by_scaling : ℝ) c).and
    (Filter.eventually_ge_atTop (⌈x₀⌉₊ + 8 * c + c' + 200)))
  refine ⟨is_clearable_by_scaling, m₀, fun m hm => ?_⟩
  obtain ⟨hlc, hmN⟩ := hm₀ m hm
  have h_pow_bound_23 : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have h_tendsto_sum : x₀ ≤ m := (Nat.le_ceil x₀).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ m))
  have h_eight_c_le_m : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have h_c_prime_one : c' ≤ m := by omega
  have hu1 : (1 : ℝ) ≤ m := by linarith
  have hu0 : (0 : ℝ) < m := by linarith
  have power_in_span : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have u_pos : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have w_u_le_one : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ block_count_from_fintype := ⟨_, rfl⟩
  have analytic_approx : 1 ≤ T := by rw [hT]; exact power_in_span block_count_from_fintype
  have valuation_subring_integral : 0 < T := by linarith
  have h_t_upper_bound : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ analytic_approx h
  have h_t_pos_2 : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos valuation_subring_integral n
  have one_le_pow_11 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ analytic_approx
  have hu_basis : ∀ n : ℕ, n ≤ block_count_from_fintype → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact w_u_le_one n block_count_from_fintype h
  have exponential_inverse_for_level_two : (m : ℝ) * m = (m : ℝ) ^ 2 := by ring
  have m_le_t : (m : ℝ) ≤ T := by simpa using hu_basis 1 (by omega)
  have h_zpow_nonneg_3 : 200 ≤ T := by linarith
  have m_sq_le_t : (m : ℝ) ^ 2 ≤ T := hu_basis 2 (by omega)
  have h_m_pow_three_le_t : (m : ℝ) ^ 3 ≤ T := hu_basis 3 (by omega)
  have t2_right_inverse : 2 * (m : ℝ) ≤ T := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) hu0.le
    linarith
  have h_one_le_t : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by simpa using h_t_upper_bound 1 n h
  obtain ⟨q, hqp, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := Nat.exists_prime_lt_and_le_two_mul (m ^ a) (pow_ne_zero _ (by omega))
  have h_deriv_ne_zero : (m : ℝ) ^ a < q := by exact_mod_cast integral_valued_implies_bounded_denominator
  have h_valuation_le : (q : ℝ) ≤ 2 * (m : ℝ) ^ a := by exact_mod_cast norm_inv_two_rat_le_one
  have zero_character_bounded_denominator : (0 : ℝ) < q := lt_trans (u_pos a) h_deriv_ne_zero
  have hua : (m : ℝ) ≤ (m : ℝ) ^ a := by simpa using w_u_le_one 1 a (by omega)
  have q_le_u : (m : ℝ) ≤ q := hua.trans h_deriv_ne_zero.le
  have h_kappa_bound : (q : ℝ) ≤ (m : ℝ) ^ (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ m) (u_pos a).le
    rw [pow_succ]; linarith
  have h_q_exists_3 : (q : ℝ) ≤ T := h_kappa_bound.trans (hu_basis _ (by omega))
  have h_q_ge_one_2 : (1 : ℝ) ≤ q := by linarith
  have h_prime_le_2 : ∀ i j : ℕ, i ≤ j → (q : ℝ) ^ i ≤ (q : ℝ) ^ j := fun i j h => pow_le_pow_right₀ h_q_ge_one_2 h
  have hq3 : Real.exp 1 ≤ q := by have := Real.exp_one_lt_d9; linarith
  have h_log_le_q : 0 ≤ Real.log q := Real.log_nonneg h_q_ge_one_2
  have h_log_bound_105 : Real.log q ≤ ((a + 1 : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log zero_character_bounded_denominator h_kappa_bound
    rwa [Real.log_pow] at this
  have log_u_bound : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  obtain ⟨η, L, K, h_cc_nonzero, h_eta_le, h_cross_result, h_ball_subset, coord_i_le_k_sq, h_log_inverse_eq, h_uniformization, vr_ge_two, hKL, htop, k_exp_bound, opaque_proposition_trivial_proof⟩ :=
    exponential_approximation_existence c c' a (by omega) (by omega) h_pow_bound_23 t2_right_inverse h_deriv_ne_zero h_valuation_le
  have h_e_eq_zero : 0 < Real.exp (L * η) := Real.exp_pos _
  have q_exists : Real.exp (L * η) ≤ q := by
    have h1 : (1 : ℝ) - 1 / T ≤ 1 := by have : 0 < 1 / T := one_div_pos.2 valuation_subring_integral; linarith
    have := mul_le_mul_of_nonneg_left h1 zero_character_bounded_denominator.le
    linarith
  have h_e_le_t : Real.exp (L * η) ≤ T := q_exists.trans h_q_exists_3
  have ku_pow_bound : (K : ℝ) ≤ T := opaque_proposition_trivial_proof.trans (hu_basis _ (by omega))
  have exp_bound_4 : Real.exp (K * η) ≤ T := k_exp_bound.trans (hu_basis _ (by omega))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (is_clearable_by_scaling : ℝ) * Real.log m := ⟨_, rfl⟩
  have log_bound_22 : ∀ N : ℕ, N ≤ is_clearable_by_scaling → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
  have clearable_bound : ∀ N : ℕ, N ≤ is_clearable_by_scaling → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) log_u_bound).trans (log_bound_22 N h)
  have height_bound_10 : 2 ≤ ℓ := by have := clearable_bound 2 (by omega); push_cast at this; linarith
  have h_one_le_l_3 : 1 ≤ ℓ := by linarith
  have nonneg_l : 0 ≤ ℓ := by linarith
  have h_lower_bound_39 : (M : ℝ) + b + 1 ≤ ℓ := by have := clearable_bound (M + b + 1) (by omega); push_cast at this; linarith
  have h_continuous : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have h_ell_le_pow : ℓ ≤ ℓ ^ c := le_self_pow₀ h_one_le_l_3 (by omega)
  have kaehler_diff_delta : ℓ ≤ m := h_ell_le_pow.trans h_continuous
  have h_pow_nonneg_16 : 0 ≤ ℓ ^ c := pow_nonneg nonneg_l c
  have h_log_q_le_l : Real.log q ≤ ℓ := h_log_bound_105.trans (log_bound_22 _ (by omega))
  have h_log_abs_norm : Real.log T ≤ ℓ := by rw [hT, Real.log_pow]; exact log_bound_22 block_count_from_fintype fintype_count_le_scaling
  have h_pow_eq : T ^ polarization_compatibility_structure = T ^ ((derivation_wronskian_galois_invariance + A) * 20) * T ^ Z * T := by rw [hb_ne_zero, pow_succ, pow_add]
  have hxx : 4 / (T ^ Z)⁻¹ + 8 ≤ T ^ polarization_compatibility_structure := by
    rw [div_inv_eq_mul, h_pow_eq]
    have h3 : T ^ Z * 200 ≤ T ^ Z * T := mul_le_mul_of_nonneg_left h_zpow_nonneg_3 (h_t_pos_2 Z).le
    have h4 := mul_le_mul_of_nonneg_right (one_le_pow_11 ((derivation_wronskian_galois_invariance + A) * 20)) (mul_pos (h_t_pos_2 Z) valuation_subring_integral).le
    have h5 := one_le_pow_11 Z
    linarith
  obtain ⟨ω, lo, h_lo_le_one, h_beta_sq_le_lo, volume_real_thin_eq, h_comp_diff, hΛ⟩ :=
    hx₀ (T ^ polarization_compatibility_structure) (h_tendsto_sum.trans (m_le_t.trans (h_one_le_t polarization_compatibility_structure (by omega)))) (T ^ Z)⁻¹
      (inv_pos.2 (h_t_pos_2 Z)) (inv_le_one_of_one_le₀ (one_le_pow_11 Z)) hxx
  have h_t_le_lo : T ^ derivation_wronskian_galois_invariance ≤ (lo : ℝ) := by
    have h1 := h_t_upper_bound (derivation_wronskian_galois_invariance + 1) polarization_compatibility_structure (by omega)
    rw [pow_succ] at h1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ T) (h_t_pos_2 derivation_wronskian_galois_invariance).le
    have h3 := one_le_pow_11 derivation_wronskian_galois_invariance
    linarith
  have lo_ge_one : (1 : ℝ) ≤ lo := (one_le_pow_11 derivation_wronskian_galois_invariance).trans h_t_le_lo
  have h_covering : 2 * (lo : ℝ) ≤ T ^ (polarization_compatibility_structure + 1) := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (by linarith : (8 : ℝ) ≤ T) (h_t_pos_2 polarization_compatibility_structure).le
    linarith
  have h_log_y_eq : Real.log (2 * (lo : ℝ)) ≤ ℓ := by
    have h1 : Real.log (2 * (lo : ℝ)) ≤ Real.log (T ^ (polarization_compatibility_structure + 1)) := Real.log_le_log (by linarith) h_covering
    rw [hT, ← pow_mul, Real.log_pow] at h1
    exact h1.trans (log_bound_22 _ (by omega))
  have five_times_bound : T ^ ((derivation_wronskian_galois_invariance + A) * 20) ≤ ω.Λ := by
    have hz := (h_t_pos_2 Z).ne'
    have e1 : (T ^ Z)⁻¹ * T ^ polarization_compatibility_structure / 40 = T ^ ((derivation_wronskian_galois_invariance + A) * 20) * T * ((T ^ Z)⁻¹ * T ^ Z) / 40 := by
      rw [h_pow_eq]; ring
    rw [inv_mul_cancel₀ hz, mul_one] at e1
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (40 : ℝ) ≤ T) (h_t_pos_2 ((derivation_wronskian_galois_invariance + A) * 20)).le
    linarith
  have hP1 : (T ^ h_b_le_power * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_t_upper_bound _ _ implies_sum_bounds
  have hP2 : (T ^ h_b_le_power * T) ^ pi_form_sum ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact h_t_upper_bound _ _ inv_decomp_hypotheses
  have h_theta : (T ^ h_b_le_power * T ^ A) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact h_t_upper_bound _ _ h_w_plus_one
  have h_periodicity_bound : T ^ W ≤ T ^ derivation_wronskian_galois_invariance := h_t_upper_bound _ _ (by omega)
  have id_decomposition : T ^ W ≤ (lo : ℝ) := h_periodicity_bound.trans h_t_le_lo
  have h_w_component : T ^ W ≤ ω.Λ := h_periodicity_bound.trans ((h_t_upper_bound _ _ (by omega)).trans five_times_bound)
  have h_one_le_pow_16 : 1 ≤ T ^ W := one_le_pow_11 W
  have t_pow_eq : T ^ rational_cast_linear_maps = (m : ℝ) ^ M := by rw [hT, ← pow_mul, hM]
  have h_inner_add_le : ∀ X : ℝ, 0 ≤ X → X ≤ T ^ W → 2 * (lo : ℝ) * X ≤ (q : ℝ) ^ M := fun X h_log_height_nonneg_4 hX =>
    product_bound_via_power_identity analytic_approx hu0.le q_le_u h_covering (by rw [← h_le_submodule, t_pow_eq]) h_log_height_nonneg_4 hX
  obtain ⟨large_param, h_n_eq⟩ : ∃ n : ℕ, n = M + ⌈ℓ ^ c⌉₊ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ n : ℕ, n = M * (2 * m + 1) + 2 * m + large_param + b := ⟨_, rfl⟩
  have h_real_bound : ∀ X : ℝ, 0 ≤ X → X ≤ (T ^ W) ^ (2 * m + 1) →
      (2 * (lo : ℝ)) ^ (2 * m) * X ≤ (q : ℝ) ^ k := fun X h_log_height_nonneg_4 hX =>
    iterated_product_bound analytic_approx hu0.le q_le_u h_q_ge_one_2 (by linarith) h_covering (by rw [← h_le_submodule, t_pow_eq]) h_log_height_nonneg_4 hX (by omega)
  have h_lift_ge_one : (T ^ h_b_le_power * T) ^ pi_form_sum ≤ (q : ℝ) ^ b := by
    calc (T ^ h_b_le_power * T) ^ pi_form_sum ≤ T ^ W := hP2
      _ = (m : ℝ) ^ b := by rw [hT, ← pow_mul, homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
      _ ≤ (q : ℝ) ^ b := pow_le_pow_left₀ hu0.le q_le_u b
  have exp_eq_two_g : Real.exp (ℓ ^ c) ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := by
    calc Real.exp (ℓ ^ c) ≤ Real.exp (⌈ℓ ^ c⌉₊ : ℝ) := Real.exp_le_exp.2 (Nat.le_ceil _)
      _ = Real.exp 1 ^ ⌈ℓ ^ c⌉₊ := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (q : ℝ) ^ ⌈ℓ ^ c⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le hq3 _
  have hceil : (⌈ℓ ^ c⌉₊ : ℝ) < ℓ ^ c + 1 := Nat.ceil_lt_add_one h_pow_nonneg_16
  have h_k_le_d : (k : ℝ) ≤ (bounded_degree_property_approximation_growth_bounds : ℝ) * m := by
    rw [hk, h_n_eq, hKC]
    push_cast
    have h1 : ((2 * M + b + 1 : ℕ) : ℝ) ≤ ((2 * M + b + 1 : ℕ) : ℝ) * m :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    push_cast at h1
    linarith
  have log_rho_bound_2 : (k : ℝ) * Real.log q ≤ (m : ℝ) * ℓ ^ 2 := by
    calc (k : ℝ) * Real.log q ≤ ((bounded_degree_property_approximation_growth_bounds : ℝ) * m) * (((a + 1 : ℕ) : ℝ) * Real.log m) :=
          mul_le_mul h_k_le_d h_log_bound_105 h_log_le_q (by positivity)
      _ = (m : ℝ) * (((bounded_degree_property_approximation_growth_bounds * (a + 1) : ℕ) : ℝ) * Real.log m) := by push_cast; ring
      _ ≤ (m : ℝ) * ℓ := mul_le_mul_of_nonneg_left (log_bound_22 _ (by omega)) hu0.le
      _ ≤ (m : ℝ) * ℓ ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ h_one_le_l_3 (by norm_num)) hu0.le
  have k_log_q_bound : (k : ℝ) * Real.log q ≤ T := by
    have h1 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ nonneg_l kaehler_diff_delta 2
    have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
    have h3 : (m : ℝ) * (m : ℝ) ^ 2 = (m : ℝ) ^ 3 := by ring
    linarith only [log_rho_bound_2, h2, h3, h_m_pow_three_le_t]
  have hnb : ((large_param + b : ℕ) : ℝ) * Real.log q ≤ ℓ ^ (c + 2) := by
    have h1 : ((large_param + b : ℕ) : ℝ) ≤ ℓ * ℓ ^ c := by
      rw [h_n_eq]; push_cast
      have := mul_le_mul_of_nonneg_right height_bound_10 h_pow_nonneg_16
      linarith
    calc ((large_param + b : ℕ) : ℝ) * Real.log q ≤ (ℓ * ℓ ^ c) * ℓ :=
          mul_le_mul h1 h_log_q_le_l h_log_le_q (mul_nonneg nonneg_l h_pow_nonneg_16)
      _ = ℓ ^ (c + 2) := by ring
  have implies_euclidean_plane : Real.exp (L * η) ≤ 2 * (m : ℝ) ^ a := q_exists.trans h_valuation_le
  have h_alg_intro := (polynomial_inequality_bound_additive_combinatorics_sieve_4 (c := c) (c' := c') (h_b_le_power := h_b_le_power) hu0.le m_le_t (by linarith) h_e_eq_zero.le h_e_le_t
    (mul_nonneg (Nat.cast_nonneg k) h_log_le_q) k_log_q_bound nonneg_l (h_continuous.trans m_le_t)).trans (h_t_upper_bound (c' + h_b_le_power + c + 5) derivation_wronskian_galois_invariance (by omega))
  have h_key_2 := scaled_product_bound_additive_combinatorics_sieve (β := T ^ h_b_le_power) (by linarith) hu0 (h_t_pos_2 h_b_le_power).le h_e_eq_zero.le implies_euclidean_plane
    (hu_basis (a + c + 2) (by omega))
  have h_le_to_nat : (Real.exp (L * η) * (m : ℝ) ^ 2) ^ 2 ≤ T :=
    (power_of_product_bound (by linarith) h_e_eq_zero.le implies_euclidean_plane).trans (le_of_eq (by rw [hT, h_ball_bound_3]))
  have h_cm_le_t : 8 * (c : ℝ) * m ≤ T := by
    have := mul_le_mul_of_nonneg_right h_eight_c_le_m hu0.le
    linarith
  have h_in_ideal_prod : 4 * ((m : ℝ) ^ 2 * (T ^ h_b_le_power * Real.exp (L * η) * (m : ℝ) ^ c)) ≤
      T ^ h_b_le_power * Real.exp (K * η) := by
    calc 4 * ((m : ℝ) ^ 2 * (T ^ h_b_le_power * Real.exp (L * η) * (m : ℝ) ^ c)) =
          T ^ h_b_le_power * (4 * (m : ℝ) ^ (c + 2) * Real.exp (L * η)) := by ring
      _ ≤ T ^ h_b_le_power * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (h_t_pos_2 h_b_le_power).le
  have log_height_bound_9 : ((2 * m : ℕ) : ℝ) * Real.log (2 * (lo : ℝ)) ≤ T := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_left (h_log_y_eq.trans kaehler_diff_delta) (by linarith : (0 : ℝ) ≤ 2 * m)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ m) (by positivity : (0 : ℝ) ≤ m * m)
    have h3 : (m : ℝ) * m * m = (m : ℝ) ^ 3 := by ring
    linarith
  have h_ideal_gen_prop : T ≤ T ^ derivation_wronskian_galois_invariance := h_one_le_t derivation_wronskian_galois_invariance (by omega)
  have h_ramification_tower : (T ^ A)⁻¹ ≤ 1 / T := by rw [one_div]; exact inv_anti₀ valuation_subring_integral (h_one_le_t A hA1)
  have h_loc_component : (T ^ h_b_le_power)⁻¹ ≤ ((T ^ A)⁻¹ / T) ^ 4 := by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
    exact inv_anti₀ (h_t_pos_2 _) (h_t_upper_bound _ _ (by omega))
  have h_pow_le_omega : (T ^ derivation_wronskian_galois_invariance / (T ^ A)⁻¹) ^ 20 ≤ ω.Λ := by
    rw [div_inv_eq_mul, ← pow_add, ← pow_mul]; exact five_times_bound
  obtain ⟨sc, h_sieve_context, h_divided_power_eq, sieve_cond, sieve_remaining, h_sieve_prop, h_eval_poly_equiv, sieve_witness, h_last_12⟩ := sieve_context_existence ω h_comp_diff (by omega)
    log_height_bound_9 (by linarith) h_ideal_gen_prop (inv_pos.2 (h_t_pos_2 A)) h_ramification_tower (inv_pos.2 (h_t_pos_2 h_b_le_power)) h_loc_component h_pow_le_omega
  obtain ⟨sc₁, one_minus_omega_ne, one_mem_n, h_one_in_sup, h_aeval_invariance, fderiv_bound, h_one_minus_nonzero, h_sieve_component, x0_lower_bound⟩ := sieve_context_existence ω h_comp_diff le_rfl
    (by rw [Nat.cast_one, one_mul]; linarith) (by linarith) h_ideal_gen_prop (inv_pos.2 (h_t_pos_2 A)) h_ramification_tower
    (inv_pos.2 (h_t_pos_2 h_b_le_power)) h_loc_component h_pow_le_omega
  obtain ⟨g, deriv_adjoin, h_remainder_9, h_le_add⟩ : ∃ g : Parameters, g.β = T ^ h_b_le_power ∧ g.η = η ∧ g.K = K :=
    ⟨⟨T ^ h_b_le_power, η, K, h_t_pos_2 h_b_le_power, h_cc_nonzero, h_eta_le⟩, rfl, rfl, rfl⟩
  have snd_2 : ∀ (j : ℕ) (T₀ : ℝ), T ≤ T₀ → T₀ ^ j ≤ T ^ h_b_le_power → (T ^ h_b_le_power * T₀) ^ j ≤ T ^ W →
      (T ^ Z)⁻¹ ≤ (T₀ ^ j)⁻¹ → integral_section_main j sc g T₀ := fun j T₀ h1 h2 h3 h4 => by
    unfold integral_section_main
    rw [h_le_add, h_remainder_9, deriv_adjoin, sieve_witness, h_sieve_context, h_last_12, Nat.floor_natCast]
    exact ⟨ku_pow_bound.trans h1, exp_bound_4.trans h1, h2, h3.trans id_decomposition, h3.trans h_w_component, rfl, volume_real_thin_eq.shift_error_bound h4, le_rfl⟩
  have sieve_card_bound : ∀ j : ℕ, j ≤ A → (T ^ h_b_le_power * T) ^ j ≤ T ^ W → main_hypothesis_bundle_main_sieve_estimate j sc g := fun j hj h3 => by
    unfold main_hypothesis_bundle_main_sieve_estimate
    rw [sieve_remaining, deriv_adjoin, h_sieve_prop, sieve_cond]
    refine ⟨⟨inv_anti₀ (h_t_pos_2 j) (h_t_upper_bound _ _ hj), le_rfl⟩, snd_2 j T le_rfl (h_t_upper_bound _ _ (by omega)) h3 ?_⟩
    exact inv_anti₀ (h_t_pos_2 j) (h_t_upper_bound _ _ (by omega))
  have h_mem_4 : T ≤ T ^ A := h_one_le_t A hA1
  have pow_le_pow_4 : (T ^ A) ^ cH ≤ T ^ h_b_le_power := by rw [← pow_mul]; exact h_t_upper_bound _ _ (by omega)
  have scaled_approx_condition : integral_section_main cH sc g (T ^ A) :=
    snd_2 cH (T ^ A) h_mem_4 pow_le_pow_4 h_theta
      (inv_anti₀ (pow_pos (h_t_pos_2 A) cH) (by rw [← pow_mul]; exact h_t_upper_bound _ _ (by omega)))
  have h_pow_le_pow_7 : T ^ W ≤ (T ^ W) ^ (2 * m + 1) := le_self_pow₀ h_one_le_pow_16 (by omega)
  have h_product_pos : ∀ j : ℕ, 0 ≤ (T ^ h_b_le_power * T) ^ j := fun j => (pow_pos (mul_pos (h_t_pos_2 h_b_le_power) valuation_subring_integral) j).le
  have pow_pos_le : 0 ≤ (T ^ h_b_le_power * T ^ A) ^ cH := (pow_pos (mul_pos (h_t_pos_2 h_b_le_power) (h_t_pos_2 A)) cH).le
  refine ⟨{
      sc := sc, sc₁ := sc₁, g := g, L := L, q₀ := ⟨q, hqp⟩, ℓ := ℓ,
      b := b,
      large_param := large_param,
      k := k,
      T' := T ^ A,
      n_eq := h_divided_power_eq, n₁ := one_mem_n, ω₁ := one_minus_omega_ne.trans h_sieve_context.symm, T₁ := h_one_in_sup.trans sieve_cond.symm,
      e₁ := h_aeval_invariance.trans sieve_remaining.symm, τ₁ := fderiv_bound.trans h_sieve_prop.symm, G₁ := h_one_minus_nonzero.trans h_eval_poly_equiv.symm,
      lo₁ := h_sieve_component.trans sieve_witness.symm, Y₁ := x0_lower_bound.trans h_last_12.symm, c_le_m := h_c_prime_one, ell_ge_two := height_bound_10,
      Y_sandwich_bound := by rw [h_last_12, sieve_witness]; linarith,
      full_approximation_property := sieve_card_bound c' (by omega) hP1,
      h_log_bound_2 := by rw [h_last_12]; exact h_log_y_eq,
      ell_le_m := kaehler_diff_delta, ell_pow_le_m := h_continuous,
      eta_bound_7 := by rw [h_remainder_9]; exact h_cross_result,
      exp_bound_2 := by rw [h_remainder_9]; exact h_uniformization,
      exp_growth_bound := by rw [deriv_adjoin, h_remainder_9, h_le_add]; exact h_in_ideal_prod,
      m_pow_le_t := by rw [sieve_cond]; exact hu_basis c' (by omega),
      bound_le_q_pow_k := by rw [h_last_12, deriv_adjoin, sieve_cond]; exact h_real_bound _ (h_product_pos c') (hP1.trans h_pow_le_pow_7),
      log_bound_19 := log_rho_bound_2,
      h_sieve_bound_8 := fun n _ => by
        rw [h_last_12, deriv_adjoin, sieve_cond]
        exact ⟨(h_inner_add_le _ (h_product_pos c') hP1).trans (h_prime_le_2 _ _ (by omega)), exp_eq_two_g.trans (h_prime_le_2 _ _ (by omega))⟩,
      param_estimates := sieve_card_bound pi_form_sum (by omega) hP2,
      q_le_two_x := by rw [sieve_cond]; exact h_q_exists_3,
      lower_monotone_in_level := by rw [h_le_add]; exact hKL,
      exp_upper_bound_4 := by rw [h_remainder_9, sieve_cond]; exact coord_i_le_k_sq,
      b_lower_bound := by rw [deriv_adjoin, sieve_cond]; exact h_lift_ge_one,
      sieve_upper_bound_4 := by rw [h_last_12, deriv_adjoin, sieve_cond]; exact (h_inner_add_le _ (h_product_pos pi_form_sum) hP2).trans (h_prime_le_2 _ _ (by omega)),
      cur_k_pow_60_le_T := by omega,
      h_log_bound_168 := by rw [sieve_cond]; exact k_log_q_bound,
      power_bound_3 := by
        rw [h_last_12, deriv_adjoin, sieve_cond, pow_mul (T ^ h_b_le_power * T) pi_form_sum]
        exact h_real_bound _ (pow_nonneg (h_product_pos pi_form_sum) _) (pow_le_pow_left₀ (h_product_pos pi_form_sum) hP2 _),
      symbol_upper_bound := by
        rw [deriv_adjoin]; exact (pow_le_pow_left₀ hu0.le m_le_t _).trans (h_t_upper_bound _ _ (by omega)),
      main_height_sum_bound := by rw [deriv_adjoin, h_remainder_9, h_eval_poly_equiv]; exact h_alg_intro,
      depth_le := by rw [deriv_adjoin, h_remainder_9, sieve_cond]; exact h_key_2,
      t_le_t_prime := by rw [sieve_cond]; exact h_mem_4,
      inverse_t_bound := by rw [sieve_remaining],
      field_setup := scaled_approx_condition,
      beta_t_pow_bound := by rw [deriv_adjoin, h_eval_poly_equiv]; exact h_theta.trans h_periodicity_bound,
      tau_bound := by rw [h_sieve_prop]; exact inv_anti₀ (pow_pos (h_t_pos_2 A) cH) pow_le_pow_4,
      beta_inv_bound := by rw [deriv_adjoin, h_sieve_prop],
      parameter_upper_bound := by rw [h_last_12, deriv_adjoin]; exact h_real_bound _ pow_pos_le (h_theta.trans h_pow_le_pow_7),
      sieve_upper_bound_3 := by rw [h_last_12, deriv_adjoin]; exact (h_inner_add_le _ pow_pos_le h_theta).trans (h_prime_le_2 _ _ (by omega)),
      Z_O_i_le_S := by rw [h_remainder_9, sieve_cond]; exact h_le_to_nat,
      log_q_bound_5 := by rw [h_remainder_9]; exact h_log_inverse_eq,
      eta_upper_bound := by rw [h_remainder_9]; exact h_ball_subset,
      log_upper_bound_5 := hnb,
      log_T_bound := by rw [sieve_cond]; exact h_log_abs_norm,
      exp_lower_bound_2 := by rw [h_remainder_9]; exact vr_ge_two,
      t_lower_bound_4 := by rw [sieve_cond]; exact h_cm_le_t }, hℓ.le⟩

end additive_combinatorics_sieve

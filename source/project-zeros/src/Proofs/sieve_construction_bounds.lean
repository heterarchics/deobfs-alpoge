module

public import Proofs.lattice_encoding_bounds
public import Proofs.log_power_inequalities_2
public import Proofs.predicate_monotonicity

@[expose] public section

noncomputable section

namespace spectral_character_approximation.Base.sieve_construction_bounds

open additive_combinatorics_sieve log_exponential_growth_bounds

theorem sc_component_bounds {ce c : ℕ} {B x h : ℝ} {sc : sieve_parameter_context} (hx : 1 ≤ x) (hc : c ≠ 0)
    (hS : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h) :
    1 ≤ sc.T ∧ x ≤ sc.T ∧ sc.T ≤ h ∧ 1 ≤ h * sc.T ∧ 0 ≤ Real.log sc.Y ∧
      c * Real.log (h * sc.T) ≤ Real.log sc.Y ∧ Real.log sc.T ≤ Real.log (h * sc.T) ∧
      c * Real.log x ≤ Real.log sc.T ∧ (sc.n : ℝ) ≤ x + 1 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_prod_ne_zero : x ≤ sc.T := (le_self_pow₀ hx hc).trans hS.sc_T_lower_bound
  have height_product_bound : sc.T ≤ h := (le_self_pow₀ analytic_approx hc).trans hS.t_pow_le_h
  have one_le_ht : 1 ≤ h * sc.T := by nlinarith
  have h_lo_bounded : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.gaussian_sum_one_dim_bound
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    exact (sc.scaled_component_has P hP).1.trans (sc.scaled_component_has P hP).2
  have h_lo_le_one : 1 ≤ sc.lo := (one_le_pow₀ one_le_ht).trans hS.lower_endpoint_bound
  have hx0 : 0 < x := by linarith
  refine ⟨analytic_approx, h_prod_ne_zero, height_product_bound, one_le_ht, Real.log_nonneg (by linarith), ?_, Real.log_le_log valuation_subring_integral (by nlinarith), ?_, ?_⟩
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith) _) (hS.lower_endpoint_bound.trans h_lo_bounded)
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hx0 _) hS.sc_T_lower_bound
  · have h2 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.n_le_two_en
    linarith [Nat.ceil_lt_add_one hx0.le]

theorem sieve_construction_bound {ce c c₀ : ℕ} {B x h η h_sieve_param_2 x_threshold M a : ℝ} {sc : sieve_parameter_context} (hS : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) (hx : 16 ≤ x) (l_x_prime_eq : 1 ≤ Real.log x) (c_plus_eps_pos : 0 < x_threshold)
    (h_le_m_2 : x_threshold ≤ M) (bounded_height_and_index_main_implication : M * Real.log x + 3 ≤ x) (h_eta : η⁻¹ ≤ x ^ |a|) (h_nonneg_17 : 0 ≤ h_sieve_param_2)
    (h_log_nonpos : h_sieve_param_2 ≤ x_threshold * Real.log x) (homog_submodule_span : c₀ ≤ c) (h_coeff_eq_4 : (c₀ : ℝ) + x_threshold + 1 ≤ c) (h_coeff_bound_5 : |a| + 1 ≤ c) :
    integral_section_main c₀ sc (make_decay_params h η hh hη eta_bound ⌈h_sieve_param_2 / η⌉₊ ⌈Real.log 2 / η⌉₊) sc.T ∧
      (make_decay_params h η hh hη eta_bound ⌈h_sieve_param_2 / η⌉₊ ⌈Real.log 2 / η⌉₊).β⁻¹ ≤ sc.τ ∧
      ((make_decay_params h η hh hη eta_bound ⌈h_sieve_param_2 / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ c₀ ≤ sc.G := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have c0_nonneg := Nat.cast_nonneg (α := ℝ) c₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at h_coeff_eq_4
    linarith
  have hS0 := spectral_character_approximation.main_sieve_estimate.grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx1 homog_submodule_span hS
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_prod_ne_zero : x ≤ sc.T := (le_self_pow₀ hx1 hc0).trans hS.sc_T_lower_bound
  have h_x_pow_c_le_t : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.sc_T_lower_bound
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_height_eq : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have log_nonneg_22 : 0 ≤ Real.log x := by linarith
  set kl : ℕ := ⌈h_sieve_param_2 / η⌉₊ with exists_compatible_beta
  set uniform_zero_bound : ℕ := ⌈Real.log 2 / η⌉₊ with h_coeff_integrality
  have h_neq_ceiling : (kl : ℝ) ≤ h_sieve_param_2 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg h_nonneg_17 hη.le)).le
  have h_ceil_bound_17 : (uniform_zero_bound : ℝ) ≤ Real.log 2 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg hL2.le hη.le)).le
  have h_kl_eta_bound : (kl : ℝ) * η ≤ x_threshold * Real.log x + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right h_neq_ceiling hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have h_mul_eta_le_log : (uniform_zero_bound : ℝ) * η ≤ Real.log 2 + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right h_ceil_bound_17 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have exp_nilpotent_intertiner : ∀ t : ℝ, t ≤ x_threshold * Real.log x + 1 → Real.exp t ≤ x ^ (x_threshold + 1) := by
    intro t ht
    calc Real.exp t ≤ Real.exp (x_threshold * Real.log x + 1) := Real.exp_le_exp.2 ht
      _ = x ^ x_threshold * Real.exp 1 := by rw [Real.exp_add, Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
      _ ≤ x ^ x_threshold * x :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9]) (Real.rpow_pos_of_pos hx0 _).le
      _ = x ^ (x_threshold + 1) := (Real.rpow_add_one hx0.ne' x_threshold).symm
  have h_pow_le_bound : x ^ (x_threshold + 1) ≤ sc.T := (hrp (by linarith)).trans h_x_pow_c_le_t
  have h_pow_le_28 : x ^ (x_threshold + 1) ≤ sc.T ^ (c - c₀) := by
    have h1 : x ^ (x_threshold + 1) ≤ x ^ ((c - c₀ : ℕ) : ℝ) := hrp (by push_cast [Nat.cast_sub homog_submodule_span]; linarith)
    rw [Real.rpow_natCast] at h1
    exact h1.trans (pow_le_pow_left₀ hx0.le h_prod_ne_zero _)
  have h_exp_le_pow : Real.exp (kl * η) ≤ x ^ (x_threshold + 1) := exp_nilpotent_intertiner _ (by linarith)
  have mod_range_le : h * Real.exp (-(kl * η)) ≤ h := by
    have : Real.exp (-((kl : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) kl) hη.le; linarith)
    nlinarith
  have beta_ne_zero : 0 < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have h_bound_122 : sc.T ^ c₀ ≤ h * Real.exp (-(kl * η)) := by
    have h1 : sc.T ^ c₀ * sc.T ^ (c - c₀) = sc.T ^ c := by rw [← pow_add, Nat.add_sub_cancel' homog_submodule_span]
    have h2 : sc.T ^ c₀ * Real.exp (kl * η) ≤ h :=
      calc sc.T ^ c₀ * Real.exp (kl * η) ≤ sc.T ^ c₀ * sc.T ^ (c - c₀) :=
            mul_le_mul_of_nonneg_left (h_exp_le_pow.trans h_pow_le_28) (pow_nonneg valuation_subring_integral.le _)
        _ = sc.T ^ c := h1
        _ ≤ h := hS.t_pow_le_h
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h2
  have beta_in_t : (h * Real.exp (-(kl * η)) * sc.T) ^ c₀ ≤ (h * sc.T) ^ c₀ :=
    pow_le_pow_left₀ (mul_pos beta_ne_zero valuation_subring_integral).le (mul_le_mul_of_nonneg_right mod_range_le valuation_subring_integral.le) _
  have opaque_proposition_trivial_proof : (((kl + uniform_zero_bound : ℕ) : ℝ)) ≤ sc.T := by
    have h3 : h_sieve_param_2 / η ≤ x_threshold * Real.log x * x ^ |a| := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_log_nonpos h_eta (inv_nonneg.2 hη.le) (mul_nonneg c_plus_eps_pos.le log_nonneg_22)
    have h4 : Real.log 2 / η ≤ x ^ |a| := by
      rw [div_eq_mul_inv]
      have hi := inv_nonneg.2 hη.le
      have := mul_le_mul_of_nonneg_right h_log_height_eq.le hi
      linarith
    have x1_div_a_le_s : 1 ≤ x ^ |a| := Real.one_le_rpow hx1 (abs_nonneg a)
    have h5 : x ^ |a| * x ≤ sc.T := by
      rw [← Real.rpow_add_one hx0.ne']; exact (hrp (by linarith)).trans h_x_pow_c_le_t
    have reduction_coordinate_height_dichotomy : x_threshold * Real.log x * x ^ |a| ≤ M * Real.log x * x ^ |a| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_m_2 log_nonneg_22) (by linarith)
    have h7 : (M * Real.log x + 3) * x ^ |a| ≤ x * x ^ |a| := mul_le_mul_of_nonneg_right bounded_height_and_index_main_implication (by linarith)
    push_cast
    linarith
  have k_eta_bound_2 : Real.exp (((kl + uniform_zero_bound : ℕ) : ℝ) * η) ≤ sc.T := (exp_nilpotent_intertiner _ (by push_cast; linarith)).trans h_pow_le_bound
  have term_dkpmwk : (h * Real.exp (-(kl * η)))⁻¹ ≤ sc.τ := by
    rw [mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (kl * η) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left (h_exp_le_pow.trans h_pow_le_bound) (inv_nonneg.2 hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.h_bound_le_tau
  refine ⟨?_, term_dkpmwk, beta_in_t.trans hS0.threshold_bound_5⟩
  unfold integral_section_main
  exact ⟨opaque_proposition_trivial_proof, k_eta_bound_2, h_bound_122, beta_in_t.trans hS0.lower_endpoint_bound, beta_in_t.trans hS0.scale_bound, hS0.lo_is_nat_floor, hS0.thin, hS0.Y_sandwich_bound⟩

theorem exponential_product_inequalities {A x_threshold carlson_lucks_ideal ℓ valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence T_ge_ten_pow_eight valuation_ideal_bounds : ℝ} {k₁ u : ℕ} (hA : A = |carlson_lucks_ideal| + 2 * x_threshold + 4) (c_plus_eps_pos : 0 < x_threshold)
    (nonneg_l : 0 ≤ ℓ) (h_log_lower_bound_7 : (A + 5) * Real.log 2 ≤ ℓ) (from_membership : A ≤ k₁) (transfer_prop_a : (k₁ : ℝ) ≤ A + 1)
    (hu1 : ℓ ≤ u * Real.log 2) (hu2 : (u : ℝ) * Real.log 2 ≤ ℓ + Real.log 2)
    (hP1 : valuation_subring_matrix_transfer ≤ Real.exp ((1 + x_threshold) * ℓ)) (hP2 : lie_adjoint_and_bilinear_forms ≤ Real.exp ((2 + 2 * x_threshold) * ℓ))
    (h_q_plus_one_bound : product_manifold_block_decomposition ≤ Real.exp (ℓ / 8)) (card_lower_bound_5 : matrix_auxiliary_linear_relation_existence ≤ Real.exp (ℓ / 8)) (valuation_subring_integral : T_ge_ten_pow_eight ≤ Real.exp (ℓ / 8))
    (t_plus_s1_ne : valuation_ideal_bounds ≤ Real.exp (ℓ / 8)) (h_nonneg_43 : 0 ≤ lie_adjoint_and_bilinear_forms) (aeval_ne_zero_2 : 0 ≤ product_manifold_block_decomposition) (h_common_denom : 0 ≤ matrix_auxiliary_linear_relation_existence) (h_subring_nonneg : 0 ≤ T_ge_ten_pow_eight) :
    ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ ∧
      ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) ∧
      lie_adjoint_and_bilinear_forms * matrix_auxiliary_linear_relation_existence * T_ge_ten_pow_eight ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ∧
      valuation_subring_matrix_transfer * T_ge_ten_pow_eight ≤ ((2 ^ (k₁ * u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u) : ℕ) : ℝ) * valuation_ideal_bounds ≤ ((2 ^ (k₁ * u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u) : ℕ) : ℝ) * valuation_ideal_bounds ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence * T_ge_ten_pow_eight ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_nonneg_prod_8 : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have house_pow_le_pow_house : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ) = Real.exp (j * Real.log 2) := fun j => by
    push_cast; exact pow_two_as_exp j
  have h_poly_coeff_nonneg : 0 ≤ A := by rw [hA]; linarith [abs_nonneg carlson_lucks_ideal]
  have h_mul_le_mul_21 : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul from_membership hu1 nonneg_l (Nat.cast_nonneg _)
  have log_ineq_2 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ := by
    have h1 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 4) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 h_nonneg_prod_8 (by linarith)
    nlinarith
  have term_cyqaoq : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) := by
    rw [house_pow_le_pow_house]; congr 1; push_cast; ring
  have hE : ∀ (j : ℕ) (t : ℝ), t ≤ u * Real.log 2 →
      ((2 ^ j : ℕ) : ℝ) * Real.exp t ≤ ((2 ^ (j + u) : ℕ) : ℝ) := by
    intro j t ht
    rw [house_pow_le_pow_house, house_pow_le_pow_house, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  refine ⟨log_ineq_2, term_cyqaoq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [term_cyqaoq]
    have h1 : (2 + 2 * x_threshold) * ℓ + ℓ / 8 + ℓ / 8 ≤ (A + 3) * ℓ := by rw [hA]; nlinarith [abs_nonneg carlson_lucks_ideal]
    have h2 : (A + 3) * ℓ ≤ ((k₁ : ℝ) + 3) * (u * Real.log 2) := mul_le_mul (by linarith) hu1 nonneg_l (by linarith)
    calc lie_adjoint_and_bilinear_forms * matrix_auxiliary_linear_relation_existence * T_ge_ten_pow_eight ≤ Real.exp ((2 + 2 * x_threshold) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) :=
          mul_le_mul (mul_le_mul hP2 card_lower_bound_5 h_common_denom (Real.exp_pos _).le) valuation_subring_integral h_subring_nonneg (by positivity)
      _ = Real.exp ((2 + 2 * x_threshold) * ℓ + ℓ / 8 + ℓ / 8) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · rw [house_pow_le_pow_house]
    have h1 : (1 + x_threshold) * ℓ + ℓ / 8 ≤ A * ℓ := by rw [hA]; nlinarith [abs_nonneg carlson_lucks_ideal]
    calc valuation_subring_matrix_transfer * T_ge_ten_pow_eight ≤ Real.exp ((1 + x_threshold) * ℓ) * Real.exp (ℓ / 8) :=
          mul_le_mul hP1 valuation_subring_integral h_subring_nonneg (Real.exp_pos _).le
      _ = Real.exp ((1 + x_threshold) * ℓ + ℓ / 8) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; linarith)
  · exact (mul_le_mul_of_nonneg_left t_plus_s1_ne (by positivity)).trans (hE _ _ (by linarith))
  · exact (mul_le_mul_of_nonneg_left t_plus_s1_ne (by positivity)).trans (hE _ _ (by linarith))
  · have e : k₁ * u + u + 2 * u = (k₁ * u + u + u) + u := by ring
    rw [e]
    have h2 : product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence * T_ge_ten_pow_eight ≤ Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) := by
      rw [Real.exp_add, Real.exp_add]
      exact mul_le_mul (mul_le_mul h_q_plus_one_bound card_lower_bound_5 h_common_denom (Real.exp_pos _).le) valuation_subring_integral h_subring_nonneg (by positivity)
    calc ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence * T_ge_ten_pow_eight =
          ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * (product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence * T_ge_ten_pow_eight) := by ring
      _ ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := hE _ _ (by linarith)

theorem exp_product_upper_bound_sieve_construction_bounds {A ℓ triangular_number_shifted product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence H s lie_bracket_eq_x : ℝ} (h_poly_coeff_nonneg : 0 ≤ A) (nonneg_l : 0 ≤ ℓ) (term_cyqaoq : triangular_number_shifted ≤ Real.exp ((A + 7) * ℓ))
    (h_q_plus_one_bound : product_manifold_block_decomposition ≤ Real.exp (ℓ / 8)) (card_lower_bound_5 : matrix_auxiliary_linear_relation_existence ≤ Real.exp (ℓ / 8)) (hH : H ≤ Real.exp lie_bracket_eq_x)
    (aeval_ne_zero_2 : 0 ≤ product_manifold_block_decomposition) (h_common_denom : 0 ≤ matrix_auxiliary_linear_relation_existence) (h_alg_indep_apply : 0 ≤ H) (hs : (A + 8) * ℓ ≤ s * lie_bracket_eq_x) (subfield_gen_canonical_le : lie_bracket_eq_x ≤ s * lie_bracket_eq_x) :
    triangular_number_shifted * product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence * H ≤ Real.exp (3 * s * lie_bracket_eq_x) := by
  have h1 : triangular_number_shifted * product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence * H ≤ Real.exp ((A + 7) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) * Real.exp lie_bracket_eq_x :=
    mul_le_mul (mul_le_mul (mul_le_mul term_cyqaoq h_q_plus_one_bound aeval_ne_zero_2 (Real.exp_pos _).le) card_lower_bound_5 h_common_denom (by positivity)) hH h_alg_indep_apply
      (by positivity)
  refine h1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

end spectral_character_approximation.Base.sieve_construction_bounds

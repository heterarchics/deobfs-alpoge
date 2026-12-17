module
public import Proofs.diophantine_sieve_data
public import Proofs.root_monotonicity_diophantine
public import Proofs.smooth_majorant_sieve
public import Proofs.frequency_window_major_arc

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

namespace good_parameters_consequences

theorem monotone_lower_good_parameters_consequences {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc h_zeta_val : ℝ} (hz : h_zeta_val ≤ zc) (hS : zeta_root_condition w sc h η m k₀ k₁ lo U h_zeta_val) :
    zeta_root_condition w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨h1, fun q _ a b => h2 q (hz.trans a) b⟩

theorem consequences_good_parameters_consequences {ce c C₀ : ℕ} {B x witt_vector_root_data Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {M : ℕ}
    (s : partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η M) (hc : 3 ≤ c) (hTY : sc.T ≤ sc.Y) :
    Θ ^ 3 ≤ sc.T ∧ 1 ≤ h ∧ 2 ≤ Real.log sc.T ∧ Real.log sc.T ≤ Real.log sc.Y ∧
      (c : ℝ) * Real.log sc.T ≤ sc.n ∧ Real.exp η ≤ 101 / 100 := by
  have h_theta_ge_100 := s.step.ge
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_theta_ge_100
  have theta_cubed_bound : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
  have valuation_power_ratio_2 : (1000000 : ℝ) ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h_theta_ge_100 3
    norm_num at h1
    linarith
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hh : 1 ≤ h := (one_le_pow₀ analytic_approx).trans s.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_log_lower_2 : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have h_log_le_9 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log valuation_subring_integral hTY
  have s_prop : (c : ℝ) * Real.log sc.T ≤ sc.n := by
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log valuation_subring_integral (by nlinarith)
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    linarith [s.log_bound_31, mul_le_mul_of_nonneg_left h1 hc0]
  have exp_nilpotent_intertiner : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have hη := s.step.eta_le_s_neg_three
    have eta_pow_eq_scale := s.h_eta_pos_4
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right hη h3.le]
  exact ⟨theta_cubed_bound, hh, h_log_lower_2, h_log_le_9, s_prop, exp_nilpotent_intertiner⟩

end good_parameters_consequences

open good_parameters_consequences

theorem existence_of_bounded_approximation_with_exponential_decay (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ}
    {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {M m : ℕ} {k₀ : ℤ} {U : ℝ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η M → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ witt_vector_root_data → m ≤ sc.n →
    U ≤ sc.T ^ (1 / 1000 : ℝ) →
    zeta_root_condition w sc h η m k₀ (log_two_over_eta_ceil η) (3 * sc.n * Real.log sc.Y) U
        (m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n) ∧
      m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ 3 * sc.n * Real.log sc.Y := by
  obtain ⟨h_lower_bound_17, hF⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence 1
  obtain ⟨param_zero, hL⟩ := canonical_submodule_pair.theorem_sieve_with_prime_q0 hH
  refine ⟨max h_lower_bound_17 param_zero, 1, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨cS, imag_lower_bound⟩ := hL ce (le_of_max_le_right hce)
  obtain ⟨c, h_c_bound_6, h_inv_in_s, hc3⟩ : ∃ c : ℕ, cF ≤ c ∧ cS ≤ c ∧ 3 ≤ c :=
    ⟨max (max cF cS) 3, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  refine ⟨c, ?_⟩
  intro B x witt_vector_root_data Θ w sc h η M m k₀ U hx s hk₀ hX hm hU
  obtain ⟨h_omega_tends_zero, -, h_witness_24, h_obtain_4, h_lo_bounded, -⟩ := hcF hx (partial_rref_form.mono hx h_c_bound_6 le_rfl le_rfl s)
  have hTY : sc.T ≤ sc.Y := h_witness_24.trans (h_obtain_4.trans h_lo_bounded)
  obtain ⟨theta_cubed_bound, hh, h_log_lower_2, h_log_le_9, h_case, exp_nilpotent_intertiner⟩ := consequences_good_parameters_consequences s hc3 hTY
  have h_theta_ge_100 := s.step.ge
  have b_field := s.w_le_theta
  have eta_pow_eq_scale := s.h_eta_pos_4
  have h_cc_nonzero : η ≠ 0 := eta_pow_eq_scale.ne'
  have h_inv_eta_le_theta := s.step.eta
  have h_bound_117 := s.step.eta_le_s_neg_three
  have theta_plus_four_le : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have h_theta_ineq_2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by linarith
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_sc_lower_bound : 100 ≤ sc.T := by linarith
  have h_n_leq_2n : (2 : ℝ) ≤ sc.n := by exact_mod_cast s.step.h_threshold_8
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := by linarith
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have h_cs_le_c : (cS : ℝ) ≤ c := by exact_mod_cast h_inv_in_s
  have h_log_bound_116 : 2 ≤ Real.log sc.Y := h_log_lower_2.trans h_log_le_9
  have h_log_bound_40 : (cS : ℝ) * Real.log sc.T ≤ sc.n :=
    le_trans (mul_le_mul_of_nonneg_right h_cs_le_c (by linarith)) h_case
  have hk₀' : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hk₀
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := Real.one_le_exp (by nlinarith)
  have h_norm_le_t : Real.exp (-(k₀ * η)) ≤ sc.T := hX.trans (b_field.trans h_scaled_bound_le_threshold)
  have h_exp_bound_11 : 8 * Real.exp (-(k₀ * η)) ≤ sc.T := by linarith
  obtain ⟨q₀, hq, h_log_le_transfer, h_rat_between⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊ (by
    have : 0 < ⌈3 * Real.exp (-(k₀ * η))⌉₊ := Nat.ceil_pos.mpr (by linarith)
    omega)
  have hq3 : 3 * Real.exp (-(k₀ * η)) < q₀ :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h_log_le_transfer)
  have h_pow_ineq_10 : (q₀ : ℝ) ≤ 8 * Real.exp (-(k₀ * η)) := by
    have h1 : ((⌈3 * Real.exp (-(k₀ * η))⌉₊ : ℕ) : ℝ) < 3 * Real.exp (-(k₀ * η)) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h2 : (q₀ : ℝ) ≤ 2 * ((⌈3 * Real.exp (-(k₀ * η))⌉₊ : ℕ) : ℝ) := by exact_mod_cast h_rat_between
    linarith
  have zero_character_bounded_denominator : (0 : ℝ) < q₀ := by linarith
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_two_gt := Real.log_two_lt_d9
  have from_membership : ((log_two_over_eta_ceil η : ℤ) : ℝ) < Real.log 2 / η + 1 := by rw [log_two_over_eta_ceil]; exact Int.ceil_lt_add_one _
  have h_one_le_k : Real.log 2 / η ≤ ((log_two_over_eta_ceil η : ℤ) : ℝ) := by rw [log_two_over_eta_ceil]; exact Int.le_ceil _
  have h_eta_identity : ((log_two_over_eta_ceil η : ℤ) : ℝ) * η ≤ Real.log 2 + η := by
    have h1 := mul_lt_mul_of_pos_right from_membership eta_pow_eq_scale
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have h_k_pos : (0 : ℝ) < ((log_two_over_eta_ceil η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_log_two_nonneg eta_pow_eq_scale) h_one_le_k
  have h_witness_10 : k₀ ≤ log_two_over_eta_ceil η := by
    have : (0 : ℤ) < log_two_over_eta_ceil η := by exact_mod_cast h_k_pos
    omega
  have h_exp_bound_26 : Real.exp (((log_two_over_eta_ceil η : ℤ) : ℝ) * η) ≤ 2 * (101 / 100) := by
    calc Real.exp (((log_two_over_eta_ceil η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr h_eta_identity
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 * (101 / 100) := by linarith
  have h_reindex_eq : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_sc_lower_bound
  have h_ratio_in_oval : Real.exp ((log_two_over_eta_ceil η - k₀) * η) ≤ q₀ * (1 - 1 / sc.T) := by
    have e : (((log_two_over_eta_ceil η : ℤ) : ℝ) - k₀) * η = ((log_two_over_eta_ceil η : ℤ) : ℝ) * η + (-(k₀ * η)) := by ring
    rw [e, Real.exp_add]
    have h_log_height_nonneg_4 : 0 ≤ Real.exp (-(k₀ * η)) := (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_right h_exp_bound_26 h_log_height_nonneg_4
    have h2 := mul_le_mul_of_nonneg_right hq3.le (by linarith : (0 : ℝ) ≤ 1 - 1 / sc.T)
    have h3 := mul_le_mul_of_nonneg_left h_reindex_eq h_log_height_nonneg_4
    linarith
  have hτ : (h * Real.exp (k₀ * η))⁻¹ ≤ sc.τ := by
    have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
    rw [mul_inv, ← Real.exp_neg]
    calc h⁻¹ * Real.exp (-(k₀ * η)) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left h_norm_le_t (inv_nonneg.mpr height_bound_with_discriminant_height_and_lattice_definitions.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := s.transcendental_adjoin_dedekind_finite.h_bound_le_tau
  have hlen : ((log_two_over_eta_ceil η - k₀ : ℤ) : ℝ) ≤ sc.T := by
    push_cast
    have hneg : -(k₀ * η) ≤ Θ := by
      have := Real.add_one_le_exp (-(k₀ * η))
      linarith
    have hk : -(k₀ : ℝ) ≤ Θ ^ 2 := by
      have e : -(k₀ : ℝ) = (-(k₀ * η)) * η⁻¹ := by field_simp
      rw [e]
      calc (-(k₀ * η)) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right hneg (inv_nonneg.mpr eta_pow_eq_scale.le)
        _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left h_inv_eta_le_theta (by linarith)
        _ = Θ ^ 2 := by ring
    have h_k_le_card : ((log_two_over_eta_ceil η : ℤ) : ℝ) ≤ Θ + 1 := by
      have : Real.log 2 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr eta_pow_eq_scale.le) (by linarith)
      linarith
    linarith
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right h_n_leq_2n (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    have h2 := mul_le_mul_of_nonneg_left h_log_bound_116 quadratic_form_real_part_nonnegativity
    linarith
  have h_pow_le_pow_29 : U ≤ sc.T / 4 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : sc.T ^ (1 / 2 : ℝ) = Real.sqrt sc.T := (Real.sqrt_eq_rpow sc.T).symm
    have pow_k_eq_16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have h3 : 4 ≤ Real.sqrt sc.T := pow_k_eq_16 ▸ Real.sqrt_le_sqrt (by linarith)
    have h4 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt valuation_subring_integral.le
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg sc.T)
    linarith
  have h_log_inverse_eq : Real.log q₀ ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_le_log zero_character_bounded_denominator h_pow_ineq_10
  have coeff_complex_height_bound : (m : ℝ) * Real.log q₀ + cS * Real.log sc.T ≤
      m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n :=
    add_le_add (mul_le_mul_of_nonneg_left h_log_inverse_eq (Nat.cast_nonneg m)) h_log_bound_40
  have h_ten_pow_le : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have log_bound_exp_2 : Real.log (8 * Real.exp (-(k₀ * η))) ≤ Real.log sc.Y :=
    (Real.log_le_log (by linarith) h_exp_bound_11).trans h_log_le_9
  have h_second_in_k0 : (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hm' h_ten_pow_le
    have h2 := mul_le_mul_of_nonneg_left log_bound_exp_2 quadratic_form_real_part_nonnegativity
    have h3 := mul_le_mul_of_nonneg_left h_log_bound_116 quadratic_form_real_part_nonnegativity
    linarith
  exact ⟨monotone_lower_good_parameters_consequences coeff_complex_height_bound (imag_lower_bound c h_inv_in_s B x w sc h η m k₀ (log_two_over_eta_ceil η) q₀ (3 * sc.n * Real.log sc.Y) U
    s.transcendental_adjoin_dedekind_finite h_omega_tends_zero eta_pow_eq_scale (by linarith) h_witness_10 hq (h_pow_ineq_10.trans h_exp_bound_11) h_ratio_in_oval h_norm_le_t hτ (h_exp_bound_26.trans (by linarith)) hlen
    hm hlo h_pow_le_pow_29), h_second_in_k0⟩

theorem existence_of_bounded_approximation_zero_shift (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ}
    {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {M m : ℕ} {U : ℝ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η M → m ≤ sc.n → U ≤ sc.T / 4 →
    zeta_root_condition w sc h η m 0 (subexponential_matrix.log_threshold_exponent η) (3 * sc.n * Real.log sc.Y) U (5 * sc.n * Real.log 2) ∧
      5 * sc.n * Real.log 2 ≤ 3 * sc.n * Real.log sc.Y := by
  obtain ⟨h_lower_bound_17, hF⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence 1
  obtain ⟨param_zero, hL⟩ := canonical_submodule_pair.theorem_sieve_with_fixed_prime_5 hH
  refine ⟨max h_lower_bound_17 param_zero, 1, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨cS, imag_lower_bound⟩ := hL ce (le_of_max_le_right hce)
  obtain ⟨c, h_c_bound_6, h_inv_in_s, hc3⟩ : ∃ c : ℕ, cF ≤ c ∧ cS ≤ c ∧ 3 ≤ c :=
    ⟨max (max cF cS) 3, le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
      le_max_right _ _⟩
  refine ⟨c, ?_⟩
  intro B x witt_vector_root_data Θ w sc h η M m U hx s hm hU
  obtain ⟨h_omega_tends_zero, -, h_witness_24, h_obtain_4, h_lo_bounded, -⟩ := hcF hx (partial_rref_form.mono hx h_c_bound_6 le_rfl le_rfl s)
  have hTY : sc.T ≤ sc.Y := h_witness_24.trans (h_obtain_4.trans h_lo_bounded)
  obtain ⟨theta_cubed_bound, hh, h_log_lower_2, h_log_le_9, h_case, exp_nilpotent_intertiner⟩ := consequences_good_parameters_consequences s hc3 hTY
  have h_theta_ge_100 := s.step.ge
  have eta_pow_eq_scale := s.h_eta_pos_4
  have h_cc_nonzero : η ≠ 0 := eta_pow_eq_scale.ne'
  have h_inv_eta_le_theta := s.step.eta
  have h_bound_117 := s.step.eta_le_s_neg_three
  have theta_plus_four_le : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have h_theta_ineq_2 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith
  have h_n_leq_2n : (2 : ℝ) ≤ sc.n := by exact_mod_cast s.step.h_threshold_8
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := by linarith
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have h_cs_le_c : (cS : ℝ) ≤ c := by exact_mod_cast h_inv_in_s
  have h_log_bound_116 : 2 ≤ Real.log sc.Y := h_log_lower_2.trans h_log_le_9
  have h_log_bound_40 : (cS : ℝ) * Real.log sc.T ≤ sc.n :=
    le_trans (mul_le_mul_of_nonneg_right h_cs_le_c (by linarith)) h_case
  have h_log_bound_68 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_log_nonneg_3 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have from_membership : ((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [subexponential_matrix.log_threshold_exponent]; exact Int.ceil_lt_add_one _
  have h_one_le_k : Real.log 1.8 / η ≤ ((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) := by rw [subexponential_matrix.log_threshold_exponent]; exact Int.le_ceil _
  have h_eta_identity : ((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right from_membership eta_pow_eq_scale
    have e : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have h_k_pos : (0 : ℝ) < ((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos h_log_bound_68 eta_pow_eq_scale) h_one_le_k
  have h_witness_10 : (0 : ℤ) ≤ subexponential_matrix.log_threshold_exponent η := by
    have : (0 : ℤ) < subexponential_matrix.log_threshold_exponent η := by exact_mod_cast h_k_pos
    omega
  have h_exp_bound_26 : Real.exp (((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) :=
          Real.exp_le_exp.mpr h_eta_identity
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have h_k_le_card : ((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) ≤ Θ + 1 := by
    have : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr eta_pow_eq_scale.le) (by linarith)
    linarith
  have linear_le_tower := Real.log_two_gt_d9
  have h_log_two_2 := Real.log_two_lt_d9
  have h_norm_bound_22 : Real.log 5 ≤ 3 * Real.log 2 := by
    have opaque_ten_hypothesis_implication_chain : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    rw [← opaque_ten_hypothesis_implication_chain]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have log_five_nonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have coeff_complex_height_bound : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 5 * sc.n * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hm' log_five_nonneg
    have h2 := mul_le_mul_of_nonneg_left h_norm_bound_22 quadratic_form_real_part_nonnegativity
    have h3 := mul_le_mul_of_nonneg_left linear_le_tower.le quadratic_form_real_part_nonnegativity
    linarith
  have h_second_in_k0 : 5 * sc.n * Real.log 2 ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_left h_log_two_2.le quadratic_form_real_part_nonnegativity
    have h2 := mul_le_mul_of_nonneg_left h_log_bound_116 quadratic_form_real_part_nonnegativity
    linarith
  exact ⟨monotone_lower_good_parameters_consequences coeff_complex_height_bound (imag_lower_bound c h_inv_in_s B x w sc h η m 0 (subexponential_matrix.log_threshold_exponent η)
    (3 * sc.n * Real.log sc.Y) U s.transcendental_adjoin_dedekind_finite h_omega_tends_zero eta_pow_eq_scale (by linarith) h_witness_10
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact s.transcendental_adjoin_dedekind_finite.h_inv_le_tau)
    (h_exp_bound_26.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm (by
      have h1 := mul_le_mul_of_nonneg_right h_n_leq_2n (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
      have h2 := mul_le_mul_of_nonneg_left h_log_bound_116 quadratic_form_real_part_nonnegativity
      linarith) hU), h_second_in_k0⟩

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

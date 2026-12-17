module

public import Proofs.diophantine_approximation_main
public import Proofs.analytic_parameter_bounds
public import Proofs.analytic_pair_bound

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results

open spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results.analytic_error_bounds

set_option maxHeartbeats 800000 in
theorem main_sieve_bound_diophantine_approximation_main_results (C : ℝ) (mod_Mprime_lift cN : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {T Θ h η ϖ J o ε radius_val R D z ℓ Hn one_le_I_one A w_real_var : ℝ} {t : ℝ≥0} {k M m a : ℕ},
    100 ≤ Real.log T → Real.log T ≤ Θ → Θ ^ c ≤ T → T ^ c ≤ h → T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ h →
    16 * h ≤ k * (t : ℝ) → 3 ≤ k → (k : ℝ) ≤ T ^ (1 / 1000 : ℝ) →
    T ^ (-(1 / 2 : ℝ)) ≤ η → η ≤ Θ ^ (-(c : ℝ)) →
    4 ≤ J → J ≤ T → 0 ≤ ϖ → ϖ ^ 2 = 10 * Real.log J / J → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    0 ≤ o → o ≤ T ^ (-(1 / 2 : ℝ)) → 0 ≤ radius_val → radius_val ≤ T⁻¹ → 0 ≤ ε → ε ≤ 1 →
    1 ≤ M → (M : ℝ) * z ≤ T ^ (1 / 1000 : ℝ) → 1 ≤ z → z ≤ Θ → (m : ℝ) ≤ Θ →
    0 ≤ R → R / Real.sqrt M ≤ Θ → 1 ≤ ℓ → ℓ ≤ Θ → 1 ≤ Hn → Real.log (2 * Hn) ≤ Θ →
    0 ≤ one_le_I_one → one_le_I_one ≤ 1 → 1 / 2 ≤ A → A ≤ 1 → 0 ≤ w_real_var → 1 ≤ a → a ≤ 2 →
    ∃ b R₀ : ℕ, 1 ≤ b ∧ b ∣ R₀ ∧
      (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) ≤ R₀ ∧
      (R₀ : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (M * z) * ℓ + 6) ∧
      R₀ / (t : ℝ) + o + 3 * radius_val + 5 / t + 300 * Real.sqrt (M * z) * ℓ ≤ R + 600 * Real.sqrt (M * z) * ℓ ∧
      ∀ (h_remaining_22 main_quantity η' S S' x_real : ℝ),
        h_remaining_22 ≤ k * t * (D + x_real) →
        main_quantity ≤ (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + one_le_I_one) * Real.sqrt M)) - η') * η' +
          (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + one_le_I_one) * Real.sqrt M)) - η') ^ 2 / (2 * k) →
        0 ≤ η' →
        k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one)) * Real.sqrt M) ≤ η' →
        3 / 4 * Real.sqrt S ≤ Real.sqrt S' → Real.sqrt S' ≤ Real.sqrt S → S ≤ m * M →
        k * t * (S - S') / 2 ≤ A * h * w_real_var + 2 * h * η * M →
        (h_remaining_22 + Real.log a * main_quantity +
                        12 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) *
                          (2 * ((t : ℝ) * (o + 3 * radius_val) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M +
                            Real.sqrt (error_bound_expression_diophantine_approximation_main_results mod_Mprime_lift Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T) / ⌊T ^ (1 / 100 : ℝ)⌋₊) + b) +
                        4 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) * error_bound_expression_diophantine_approximation_main_results mod_Mprime_lift Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T /
                          ((⌊T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * b) +
                        C * k * (2 * R₀ : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
                        C * k ^ 2 * (2 * R₀ : ℕ) * Real.log (2 * a * ⌈Hn⌉₊ * k * (2 * R₀ : ℕ))) / (k * t) ≤
          D + x_real + A * h * w_real_var * Real.log a +
            M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one) + t + Real.sqrt (k * (k * t) * h * ϖ) +
              (k * t + h) * T ^ (-(1 / 300 : ℝ))) := by
  obtain ⟨def_energy_form, h_n_ne_zero_2⟩ : ∃ n : ℕ, |C| ≤ n := ⟨⌈|C|⌉₊, Nat.le_ceil _⟩
  refine ⟨3000 * (mod_Mprime_lift + cN + def_energy_form + 20), fun c hc => ?_⟩
  intro T Θ h η ϖ J o ε radius_val R D z ℓ Hn one_le_I_one A w_real_var t k M m a h_log_abs_norm hΘ h_third_3 height_product_bound h_tendsto_2 h_log_height_bound hhk k_at_least_three h_length_bound_2 eta_le_one h_lift_solution
    conjecture_main_2 equiv_invariance_2 h_varpi_ne_zero term_wsfdwl le_one_2 h_o_nonneg ho h_delta_nonneg_3 hδ hε0 epsilon_minus_one_mem hM1 h_m_le_z coordinate_satisfies_H h_sqrt_le_theta_2 h_m_le_theta r_nonneg h_intro_14 h_one_le_l_3 h_mul_ineq hn_ge_one h_fl_apply log_bound_hypothesis h_log_a_bound
    hA1 hA2 algebra_map_delta_ne_zero imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer
  have h_alg_map_in_e : (mod_Mprime_lift + cN + def_energy_form + 20) * 3000 ≤ c := (Nat.mul_comm _ _).trans_le hc
  have hc1 : mod_Mprime_lift + cN + def_energy_form + 20 ≤ c := le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) h_alg_map_in_e
  clear hc
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := le_trans h_log_abs_norm hΘ
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (pow_pos h_cast_nonneg_4 c) h_third_3
  have eigenvector_witness : ∀ j : ℕ, j ≤ c → Θ ^ j ≤ Θ ^ c := fun j hj => pow_le_pow_right₀ h_defect_lower_bound hj
  have h_det_norm_lower_bound : ∀ j : ℕ, j + 4 ≤ c → 10 ^ 8 * Θ ^ j ≤ Θ ^ c := by
    intro j hj
    have e1 : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
        _ ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) h_theta_ge_100 4
    calc (10 : ℝ) ^ 8 * Θ ^ j ≤ Θ ^ 4 * Θ ^ j := mul_le_mul_of_nonneg_right e1 (pow_nonneg h_cast_nonneg_4.le _)
      _ = Θ ^ (j + 4) := by ring
      _ ≤ Θ ^ c := eigenvector_witness _ hj
  set u := T ^ (1 / 3000 : ℝ) with h_u_exists_2
  have hu0 : 0 < u := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_product_bound_7 : ∀ n : ℕ, u ^ n = T ^ ((n : ℝ) / 3000) := by
    intro n
    rw [h_u_exists_2, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    congr 1
    ring
  have h_mem_filter : T = u ^ 3000 := by rw [h_product_bound_7]; norm_num
  have h_finrank_bound_4 : T ^ (1 / 1000 : ℝ) = u ^ 3 := by rw [h_product_bound_7]; norm_num
  have lam_ge_hundred : T ^ (1 / 100 : ℝ) = u ^ 30 := by rw [h_product_bound_7]; norm_num
  have exp_t_lower_bound : T ^ (-(1 / 300 : ℝ)) = (u ^ 10)⁻¹ := by rw [Real.rpow_neg valuation_subring_integral.le, h_product_bound_7]; norm_num
  have h2 : T ^ (-(1 / 2 : ℝ)) = (u ^ 1500)⁻¹ := by rw [Real.rpow_neg valuation_subring_integral.le, h_product_bound_7]; norm_num
  have hensel_iteration_witness : Θ ^ (mod_Mprime_lift + cN + def_energy_form + 20) ≤ u := by
    have e1 : (Θ ^ (mod_Mprime_lift + cN + def_energy_form + 20)) ^ 3000 ≤ u ^ 3000 := by
      calc (Θ ^ (mod_Mprime_lift + cN + def_energy_form + 20)) ^ 3000 = Θ ^ ((mod_Mprime_lift + cN + def_energy_form + 20) * 3000) := (pow_mul Θ _ 3000).symm
        _ ≤ Θ ^ c := eigenvector_witness _ h_alg_map_in_e
        _ ≤ T := h_third_3
        _ = u ^ 3000 := h_mem_filter
    exact (pow_le_pow_iff_left₀ (pow_nonneg h_cast_nonneg_4.le _) hu0.le (by norm_num)).1 e1
  clear h_alg_map_in_e
  have theta_le_u : Θ ≤ u := le_trans (le_self_pow₀ h_defect_lower_bound (by omega)) hensel_iteration_witness
  have h_pow_le_pow_56 : (100 : ℝ) ≤ u := le_trans h_theta_ge_100 theta_le_u
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have analytic_approx : (1 : ℝ) ≤ T := by rw [h_mem_filter]; exact one_le_pow₀ hu1
  have inv_four_u_le_inv_four : (4 : ℝ) ≤ u ^ 30 := le_trans (by norm_num) (le_trans h_pow_le_pow_56 (le_self_pow₀ hu1 (by norm_num)))
  have height_of_finite_family_nonneg : (0 : ℝ) < t := lt_of_lt_of_le (pow_pos valuation_subring_integral c) h_tendsto_2
  have t_le_t_real : T ≤ (t : ℝ) := le_trans (by simpa using pow_le_pow_right₀ analytic_approx (by omega : 1 ≤ c)) h_tendsto_2
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hku : (k : ℝ) ≤ u ^ 3 := by rw [← h_finrank_bound_4]; exact h_length_bound_2
  have h_m_ge_one : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have h_mul_vec_zero : (M : ℝ) ≤ u ^ 3 := by
    rw [← h_finrank_bound_4]; exact le_trans (le_mul_of_one_le_right (by positivity) coordinate_satisfies_H) h_m_le_z
  have h_cubed_le_t : u ^ 3 ≤ T := by rw [h_mem_filter]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have theorem_implies : (k : ℝ) ≤ t := le_trans (le_trans hku h_cubed_le_t) t_le_t_real
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := le_trans height_of_finite_family_nonneg.le h_log_height_bound
  set s := Real.sqrt (t : ℝ) with h_s_def
  have height_one_spectrum_of_maximal : (t : ℝ) = s ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg t)).symm
  have hs : u ^ 3000 ≤ s := by
    rw [h_s_def, ← h_mem_filter]
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq valuation_subring_integral.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (le_trans (pow_le_pow_right₀ analytic_approx (by omega)) h_tendsto_2)
  set derivation_value_valuation_bound := ⌊T ^ (1 / 100 : ℝ)⌋₊ with hkp
  have h_one_le_pow_20 : (derivation_value_valuation_bound : ℝ) ≤ u ^ 30 := by rw [hkp, lam_ge_hundred]; exact Nat.floor_le (by positivity)
  have h_k_lt_p_sq : u ^ 30 / 4 ≤ (derivation_value_valuation_bound : ℝ) := by
    have e := Nat.lt_floor_add_one (u ^ 30)
    rw [hkp, lam_ge_hundred]
    linarith
  have h_smul_zero : (0 : ℝ) < derivation_value_valuation_bound := lt_of_lt_of_le (by positivity) h_k_lt_p_sq
  have h_one_le_bound_3 : (1 : ℝ) ≤ derivation_value_valuation_bound := by linarith
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ Θ ^ mod_Mprime_lift := one_le_pow₀ h_defect_lower_bound
  have q_le_u : Θ ^ mod_Mprime_lift ≤ u := le_trans (pow_le_pow_right₀ h_defect_lower_bound (by omega)) hensel_iteration_witness
  have h_decay_product_le_one : Θ ^ mod_Mprime_lift * k * ϖ ≤ 1 := by
    calc Θ ^ mod_Mprime_lift * k * ϖ ≤ Θ ^ c * k * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (eigenvector_witness _ (by omega)) (Nat.cast_nonneg _)) h_varpi_ne_zero
      _ = k * Θ ^ c * ϖ := by ring
      _ ≤ 1 := le_one_2
  have h32 : (t : ℝ) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [h_s_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg t)]
    norm_num
  set err := error_bound_expression_diophantine_approximation_main_results mod_Mprime_lift Θ M derivation_value_valuation_bound h ϖ t T with h_err_def
  have h_sum_bound_3 : err = Θ ^ mod_Mprime_lift * M * (derivation_value_valuation_bound * h * t * ϖ + h ^ 2 + M * derivation_value_valuation_bound ^ 2 * s ^ 3 + derivation_value_valuation_bound ^ 2 * t ^ 2 / T) := by
    rw [h_err_def, error_bound_expression_diophantine_approximation_main_results, h32]
  have h_kronecker : 0 ≤ err := by
    rw [h_sum_bound_3]
    apply mul_nonneg (mul_nonneg (pow_nonneg h_cast_nonneg_4.le _) (Nat.cast_nonneg _))
    have a1 : 0 ≤ (derivation_value_valuation_bound : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg derivation_value_valuation_bound) height_bound_with_discriminant_height_and_lattice_definitions) height_of_finite_family_nonneg.le) h_varpi_ne_zero
    have a3 : 0 ≤ (M : ℝ) * derivation_value_valuation_bound ^ 2 * s ^ 3 := mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) 3)
    have a_le_t_minus_invR_times_J_with_Q : 0 ≤ (derivation_value_valuation_bound : ℝ) ^ 2 * t ^ 2 / T := div_nonneg (by positivity) valuation_subring_integral.le
    have a2 := sq_nonneg h
    linarith
  set w := Real.sqrt (err / derivation_value_valuation_bound) with h_w_def
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨implies_sum_bounds, inv_decomp_hypotheses⟩ := sqrt_expression_double_bound (q := Θ ^ mod_Mprime_lift) (u := u) (M := (M : ℝ)) (k := (k : ℝ)) (k' := (derivation_value_valuation_bound : ℝ))
    (T := T) (h := h) (ϖ := ϖ) (t := (t : ℝ)) (s := s) (pow_nonneg h_cast_nonneg_4.le _) q_le_u h_decay_product_le_one h_varpi_ne_zero h_pow_le_pow_56 h_m_ge_one h_mul_vec_zero
    from_membership hku h_k_lt_p_sq h_one_le_pow_20 h_mem_filter height_bound_with_discriminant_height_and_lattice_definitions hhk height_one_spectrum_of_maximal hs
  rw [← h_sum_bound_3, ← h_w_def] at implies_sum_bounds inv_decomp_hypotheses
  set b : ℕ := max 1 ⌈w⌉₊ with b_def_2
  have hb1 : 1 ≤ b := le_max_left _ _
  have corollary_Q : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have b_ne_zero_x : (b : ℝ) ≠ 0 := corollary_Q.ne'
  have h_ceil_bound_13 : (b : ℝ) ≤ w + 1 := by
    rw [b_def_2, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hw0).le
  have hbw : w ≤ b := by
    have e : (⌈w⌉₊ : ℝ) ≤ b := by exact_mod_cast (le_max_right 1 ⌈w⌉₊ : ⌈w⌉₊ ≤ b)
    exact le_trans (Nat.le_ceil w) e
  have h_sqrt_nonneg_10 := Real.sqrt_nonneg (M : ℝ)
  have sqrt_le_sqrt_mul : Real.sqrt M ≤ Real.sqrt (M * z) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg _) coordinate_satisfies_H)
  have h_sqrt_ge_one_4 : (1 : ℝ) ≤ Real.sqrt (M * z) := by
    have e := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le h_m_ge_one coordinate_satisfies_H)
    rwa [Real.sqrt_one] at e
  have one_le_sqrt_mul : (1 : ℝ) ≤ Real.sqrt (M * z) * ℓ := one_le_mul_of_one_le_of_one_le h_sqrt_ge_one_4 h_one_le_l_3
  have sqrt_bound_3 : Real.sqrt M ≤ 100 * Real.sqrt (M * z) * ℓ := by
    have := mul_le_mul_of_nonneg_left h_one_le_l_3 (Real.sqrt_nonneg ((M : ℝ) * z))
    linarith
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := le_trans analytic_approx t_le_t_real
  have hbt : (b : ℝ) ≤ t * (100 * Real.sqrt (M * z) * ℓ + 1) := by
    have e := mul_le_mul_of_nonneg_left sqrt_bound_3 height_of_finite_family_nonneg.le
    linarith
  set F := (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) with h_squared_norm_bound
  have hF0 : 0 ≤ F := by
    have := Real.sqrt_nonneg ((M : ℝ) * z)
    have : 0 ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 := by linarith only [r_nonneg, one_le_sqrt_mul]
    exact mul_nonneg height_of_finite_family_nonneg.le this
  set R₀ : ℕ := b * ⌈F / b⌉₊ with h_r0_def
  have r_eq_b_times_ceil : (R₀ : ℝ) = b * ⌈F / b⌉₊ := by rw [h_r0_def, Nat.cast_mul]
  have h_ring : F ≤ R₀ := by
    rw [r_eq_b_times_ceil]
    calc F = b * (F / b) := by field_simp
      _ ≤ b * ⌈F / b⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) corollary_Q.le
  have h_intro_55 : (R₀ : ℝ) ≤ F + b := by
    rw [r_eq_b_times_ceil]
    have e := Nat.ceil_lt_add_one (div_nonneg hF0 corollary_Q.le)
    calc (b : ℝ) * ⌈F / b⌉₊ ≤ b * (F / b + 1) := mul_le_mul_of_nonneg_left e.le corollary_Q.le
      _ = F + b := by field_simp
  have h_r0_upper_bound_2 : (R₀ : ℝ) ≤ t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
    have : F + t * (100 * Real.sqrt (M * z) * ℓ + 1) = t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
      rw [h_squared_norm_bound]; ring
    linarith
  refine ⟨b, R₀, hb1, ⟨_, rfl⟩, h_ring, h_r0_upper_bound_2, ?_, ?_⟩
  · have option_equiv_eq : (R₀ : ℝ) / t ≤ R + 200 * Real.sqrt (M * z) * ℓ + 6 := by
      rw [div_le_iff₀ height_of_finite_family_nonneg]; linarith
    have h_eq_image : o ≤ 1 := by
      have : T ^ (-(1 / 2 : ℝ)) ≤ 1 := by rw [h2]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
      linarith
    have hδ1 : radius_val ≤ 1 := le_trans hδ (inv_le_one_of_one_le₀ analytic_approx)
    have frac_bound : 5 / (t : ℝ) ≤ 1 := by
      rw [div_le_one height_of_finite_family_nonneg]
      have : (100 : ℝ) ≤ T := le_trans h_pow_le_pow_56 (by rw [h_mem_filter]; exact le_self_pow₀ hu1 (by norm_num))
      linarith
    linarith
  · intro h_remaining_22 main_quantity η' S S' x_real h_pow_2 log_height_bound_7 eta_bound ideal_restriction_norm_bound im_lower_bound_relaxation hle local_smoothness gram_det_result
    have h_kt_pos : (0 : ℝ) < k * t := mul_pos (by linarith) height_of_finite_family_nonneg
    rw [div_le_iff₀ h_kt_pos]
    have h_k_ge_one_2 : 1 ≤ k := by omega
    have deficiency_eq_one : ϖ ≤ 1 := by
      have e1 : (1 : ℝ) ≤ k * Θ ^ c := one_le_mul_of_one_le_of_one_le from_membership (one_le_pow₀ h_defect_lower_bound)
      have e2 := mul_le_mul_of_nonneg_right e1 h_varpi_ne_zero
      linarith
    have h_eta_pos : 0 < η := lt_of_lt_of_le (by rw [h2]; exact inv_pos.2 (pow_pos hu0 _)) eta_le_one
    have h_eta_le_one : η ≤ 1 := le_trans h_lift_solution (Real.rpow_le_one_of_one_le_of_nonpos h_defect_lower_bound (by simp))
    have h_submodule_base_ge_one : (1 : ℝ) ≤ a := by exact_mod_cast imaginary_part_inequality
    have h_per_vertex_budget : (a : ℝ) ≤ 2 := by exact_mod_cast main_implication_one_holds_number_theoretic_transfer
    have log_a_bound_result := log_a_bound (c := c) (a := (a : ℝ)) h_k_ge_one_2 height_of_finite_family_nonneg height_bound_with_discriminant_height_and_lattice_definitions hhk h_varpi_ne_zero deficiency_eq_one hε0 epsilon_minus_one_mem log_bound_hypothesis h_log_a_bound h_eta_pos h_eta_le_one h_defect_lower_bound
      (h_det_norm_lower_bound (cN + 1) (by omega)) h_m_ge_one h_m_le_theta hA1 algebra_map_delta_ne_zero h_submodule_base_ge_one h_per_vertex_budget eta_bound ideal_restriction_norm_bound log_height_bound_7 im_lower_bound_relaxation hle local_smoothness gram_det_result
    have h_continuous_on : (⌈Hn⌉₊ : ℝ) < Hn + 1 := Nat.ceil_lt_add_one (by linarith)
    have h_valuation_eq_one : Hn ≤ (⌈Hn⌉₊ : ℝ) := Nat.le_ceil Hn
    have h_pow_pos_7 : (0 : ℝ) < 2 * ⌈Hn⌉₊ := by linarith
    have l_pos : 0 ≤ Real.log (2 * ⌈Hn⌉₊) := Real.log_nonneg (by linarith)
    have h_log_two_nonneg : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hL : Real.log (2 * ⌈Hn⌉₊) ≤ 2 * Θ := by
      have e1 : Real.log (2 * ⌈Hn⌉₊) ≤ Real.log (2 * (2 * Hn)) := Real.log_le_log h_pow_pos_7 (by linarith)
      rw [Real.log_mul (x := 2) (y := 2 * Hn) (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have omega1_relation : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have sqrt_le_m : Real.sqrt (M : ℝ) ≤ M := sqrt_le_x_for_large_x h_m_ge_one
    have h_poly_eval_zero_2 : R ≤ Θ * Real.sqrt M := by
      have b_mem_m : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by linarith)
      have := (div_le_iff₀ b_mem_m).1 h_intro_14
      linarith
    have log_height_upper_bound_height_bounds_and_monotonicity : Real.sqrt z ≤ Θ := le_trans (sqrt_le_x_for_large_x coordinate_satisfies_H) h_sqrt_le_theta_2
    have h_sqrt_bound_27 : Real.sqrt (M * z) * ℓ ≤ Θ ^ 2 * Real.sqrt M := by
      rw [Real.sqrt_mul omega1_relation]
      have := mul_le_mul (mul_le_mul_of_nonneg_left log_height_upper_bound_height_bounds_and_monotonicity h_sqrt_nonneg_10) h_mul_ineq (by linarith) (mul_nonneg h_sqrt_nonneg_10 h_cast_nonneg_4.le)
      have e : Real.sqrt (M : ℝ) * Θ * Θ = Θ ^ 2 * Real.sqrt M := by ring
      linarith
    have hρ : (R₀ : ℝ) ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by
      have h_one_le_sqrt_2 : (1 : ℝ) ≤ Real.sqrt M := by
        have e := Real.sqrt_le_sqrt h_m_ge_one
        rwa [Real.sqrt_one] at e
      have mf_height_exponent_bound : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ h_defect_lower_bound
      have i0 : Θ * Real.sqrt M ≤ Θ ^ 2 * Real.sqrt M :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ h_defect_lower_bound (by norm_num)) h_sqrt_nonneg_10
      have i_two_ge_one : (1 : ℝ) ≤ Θ ^ 2 * Real.sqrt M := one_le_mul_of_one_le_of_one_le mf_height_exponent_bound h_one_le_sqrt_2
      have alpha_plus_three_le_two_pow_i_two : R + 200 * Real.sqrt (M * z) * ℓ + 6 ≤ 207 * Θ ^ 2 * Real.sqrt M := by linarith
      have := mul_le_mul_of_nonneg_left alpha_plus_three_le_two_pow_i_two height_of_finite_family_nonneg.le
      linarith
    have hτ : (R₀ : ℝ) * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by
      have i_two_ge_one := mul_le_mul hρ hL l_pos (by positivity)
      have alpha_plus_three_le_two_pow_i_two := mul_le_mul_of_nonneg_left i_two_ge_one (sq_nonneg (k : ℝ))
      have e : (k : ℝ) ^ 2 * (207 * Θ ^ 2 * Real.sqrt M * t * (2 * Θ)) =
          414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by ring
      linarith
    have log_height_nonneg : 0 ≤ (t : ℝ) * (o + 3 * radius_val) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M := by
      have := mul_nonneg height_of_finite_family_nonneg.le (by linarith : 0 ≤ o + 3 * radius_val)
      have h_pow_le_pow_48 : 0 ≤ 20 / T := div_nonneg (by norm_num) valuation_subring_integral.le
      have := mul_nonneg (mul_nonneg height_of_finite_family_nonneg.le (by linarith : 0 ≤ ε + 9 * ϖ + 20 / T)) h_sqrt_nonneg_10
      linarith
    have he₁ : Real.sqrt err / derivation_value_valuation_bound ≤ w := by
      rw [h_w_def, Real.sqrt_div h_kronecker]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.2 h_smul_zero) (sqrt_le_x_for_large_x h_one_le_bound_3)
    have he₂ : err / (derivation_value_valuation_bound * b) ≤ w := by
      have e1 : err / (derivation_value_valuation_bound * b) = w ^ 2 / b := by
        rw [h_w_def, Real.sq_sqrt (div_nonneg h_kronecker h_smul_zero.le), div_div]
      rw [e1, div_le_iff₀ corollary_Q]
      have := mul_le_mul_of_nonneg_left hbw hw0
      linarith
    have hV0 : 0 ≤ T ^ (-(1 / 300 : ℝ)) := by rw [exp_t_lower_bound]; exact inv_nonneg.2 (pow_nonneg hu0.le _)
    have moller_remainder : ∀ n : ℕ, 10 ≤ n → (u ^ n)⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := fun n hn => by
      rw [exp_t_lower_bound]; exact inv_anti₀ (pow_pos hu0 10) (pow_le_pow_right₀ hu1 hn)
    have prime_spec_base_iff : o + 3 * radius_val ≤ 4 * T ^ (-(1 / 300 : ℝ)) := by
      have i_two_ge_one : o ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← h2]; exact ho) (moller_remainder 1500 (by norm_num))
      have alpha_plus_three_le_two_pow_i_two : radius_val ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← h_mem_filter]; exact hδ) (moller_remainder 3000 (by norm_num))
      linarith
    have h_moller_condition : 20 / T ≤ 20 * T ^ (-(1 / 300 : ℝ)) := by
      have e : T⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := by
        calc T⁻¹ = (u ^ 3000)⁻¹ := by rw [← h_mem_filter]
          _ ≤ _ := moller_remainder 3000 (by norm_num)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left e (by norm_num)
    have h_le_sqrt : ϖ ≤ Real.sqrt ϖ := sqrt_ge_x_on_unit_interval h_varpi_ne_zero deficiency_eq_one
    have h_extra_43 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg h_eta_pos.le _
    have hso := Real.sqrt_nonneg one_le_I_one
    have h_e_eq_zero : 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one := by
      have := Real.sqrt_nonneg ϖ
      linarith
    have h_lt : ε + 9 * ϖ ≤ 9 * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one) := by linarith
    have h_sqrt_eq_2 : Real.sqrt (k * (k * t) * h * ϖ) = k * Real.sqrt (t * h * ϖ) := by
      rw [show (k : ℝ) * (k * t) * h * ϖ = k ^ 2 * (t * h * ϖ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg _)]
    have h_ratio_rewrite : ((k : ℝ) * t + h) / u ^ 10 = (k * t + h) * T ^ (-(1 / 300 : ℝ)) := by
      rw [exp_t_lower_bound, div_eq_mul_inv]
    have sq_nonneg_w : (k : ℝ) * Real.sqrt M * w ≤ Real.sqrt (Θ ^ mod_Mprime_lift) * M *
        (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * T ^ (-(1 / 300 : ℝ)))) := by
      rw [h_sqrt_eq_2, ← h_ratio_rewrite]
      exact inv_decomp_hypotheses
    have h_q_plus_one_bound := sqrt_M_bound h_k_ge_one_2 height_of_finite_family_nonneg height_bound_with_discriminant_height_and_lattice_definitions h_m_ge_one h_defect_lower_bound theorem_implies hw0 hV0 h_o_nonneg h_delta_nonneg_3 prime_spec_base_iff h_moller_condition h_lt h_e_eq_zero sq_nonneg_w
    have nonneg_product_10 : 0 ≤ ((k : ℝ) * t + h) * T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) height_of_finite_family_nonneg.le) height_bound_with_discriminant_height_and_lattice_definitions) hV0
    have h_intro_50 := r0_k2L_bound (c := c) h_k_ge_one_2 height_of_finite_family_nonneg h_cast_nonneg_4 omega1_relation (Nat.cast_nonneg R₀) l_pos log_height_nonneg hw0 he₁ he₂ h_ceil_bound_13 hτ h_q_plus_one_bound h_e_eq_zero
      (Real.sqrt_nonneg _) nonneg_product_10 (h_det_norm_lower_bound (mod_Mprime_lift + 3) (by omega))
    have h_extend_scalars : C ≤ Θ ^ def_energy_form := by
      have e1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) def_energy_form
      rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at e1
      have e2 : (0 : ℝ) ≤ def_energy_form := Nat.cast_nonneg def_energy_form
      have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Θ - 1 by linarith) e2
      linarith [le_abs_self C]
    have spectrum_map_composition_2 : (1 : ℝ) ≤ F := by
      rw [h_squared_norm_bound]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 by linarith) height_of_finite_family_nonneg.le
      linarith
    have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ hu1) hs
    have homomorphism_lift_via_surjection : (k : ℝ) ≤ s := le_trans (le_trans hku (pow_le_pow_right₀ hu1 (by norm_num))) hs
    have h_ceil_bound_15 : (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t := by
      have a1 : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h_cast_nonneg_4.le theta_le_u 2
      have a2 : Real.sqrt M ≤ u ^ 3 := le_trans sqrt_le_m h_mul_vec_zero
      have a3 : (414 : ℝ) ≤ u ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_pow_le_pow_56 2)
      have a_le_t_minus_invR_times_J_with_Q : u ^ 10 ≤ T := by rw [h_mem_filter]; exact pow_le_pow_right₀ hu1 (by norm_num)
      have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
      have hu3 : (0 : ℝ) ≤ u ^ 3 := pow_nonneg hu0.le 3
      calc (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) = 414 * (k * Θ ^ 2 * Real.sqrt M) := by ring
        _ ≤ u ^ 2 * (u ^ 3 * u ^ 2 * u ^ 3) :=
          mul_le_mul a3 (mul_le_mul (mul_le_mul hku a1 (sq_nonneg _) hu3) a2 h_sqrt_nonneg_10
            (mul_nonneg hu3 hu2)) (by positivity) hu2
        _ = u ^ 10 := by ring
        _ ≤ T := a_le_t_minus_invR_times_J_with_Q
        _ ≤ t := t_le_t_real
    obtain ⟨pade_approx_main, analytic_coord_subalg⟩ := analytic_bound_pair (c := c) (C := C) (a := (a : ℝ)) (H := (⌈Hn⌉₊ : ℝ)) h_k_ge_one_2 height_of_finite_family_nonneg height_one_spectrum_of_maximal hs1 homomorphism_lift_via_surjection
      h_theta_ge_100 h_m_ge_one h_extend_scalars (h_det_norm_lower_bound (def_energy_form + 3) (by omega)) (h_det_norm_lower_bound (def_energy_form + 5) (by omega)) (le_trans hku h_cubed_le_t) hΘ hρ
      (le_trans spectrum_map_composition_2 h_ring) h_submodule_base_ge_one h_per_vertex_budget (by linarith) hL h_ceil_bound_15
    have mul_bound : ((2 * R₀ : ℕ) : ℝ) = 2 * R₀ := by rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_bound]
    have h_complex_bound : (D + x_real + A * h * w_real_var * Real.log a + M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ +
        η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one) + t + Real.sqrt (k * (k * t) * h * ϖ) +
        (k * t + h) * T ^ (-(1 / 300 : ℝ)))) * (k * t) =
        k * t * (D + x_real) + k * t * (A * h * w_real_var * Real.log a) +
          k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one))) / 2 +
          k * t * (Θ ^ c * (M * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt one_le_I_one) / 2 + t / 2 +
            Real.sqrt (k * (k * t) * h * ϖ) + (k * t + h) * T ^ (-(1 / 300 : ℝ))))) +
          k * t * (M * Θ ^ c * t) / 4 + k * t * (M * Θ ^ c * t) / 4 := by ring
    rw [h_complex_bound]
    linarith only [h_pow_2, log_a_bound_result, h_intro_50, pade_approx_main, analytic_coord_subalg]

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results

module
public import Proofs.zmod_sieve_equidistribution
public import Proofs.zmod_lift_equidistribution

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.asymptotic_dominance_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem asymptotic_dominance (A : ℝ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (Θ : ℝ) (sc : sieve_parameter_context) (M r N : ℕ),
    zmod_equidistribution_main.sieve_condition sc → 100 ≤ Θ → Θ ^ c ≤ sc.T → (M : ℝ) ≤ Θ → r + 1 ≤ M → N ≤ M →
    4 * (((r : ℝ) + 1) * r * (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt N) +
        8 * ((r : ℝ) + 1) * r * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) + zmod_equidistribution_main.sieve_decay_power sc 5) ≤
      Θ ^ (-A) * Real.sqrt M / 10 := by
  classical
  refine ⟨243 * (⌈A⌉₊ + 6), ?_⟩
  intro c hc Θ sc M r N h_omega_tends_zero hΘ h_third_3 h_card_bound_59 hrM hNM
  set a := ⌈A⌉₊ with a_norm_sq
  set K := a + 6 with h_k_def
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := h_omega_tends_zero.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := lt_of_lt_of_le one_pos h_defect_lower_bound
  have hc1 : 1 ≤ c := le_trans (by omega) hc
  set u := (Θ ^ K)⁻¹ with h_u_exists_2
  have hu0 : 0 ≤ u := by positivity
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := le_trans (le_self_pow₀ h_defect_lower_bound (by omega)) h_third_3
  have house_pow_le_pow_house : ∀ k, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => le_trans (pow_le_pow_right₀ h_defect_lower_bound hk) h_third_3
  have matroid_iso : Θ ^ K ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := by
    have h := house_pow_le_pow_house (K * 243) (by omega)
    rw [pow_mul] at h
    calc Θ ^ K = ((Θ ^ K) ^ 243) ^ (((243 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ sc.T ^ (((243 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
  have h_e_sq_le_iterate : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ u := by
    have e : zmod_equidistribution_main.sieve_decay_power sc 5 = (sc.T ^ (((243 : ℕ) : ℝ)⁻¹))⁻¹ := by
      unfold zmod_equidistribution_main.sieve_decay_power
      rw [Real.rpow_neg valuation_subring_integral.le]
      norm_num
    rw [e]
    exact inv_anti₀ (by positivity) matroid_iso
  have he1 : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ u := by
    refine le_trans ?_ h_e_sq_le_iterate
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have one_lt_e : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have h_tail_sum_2 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have h_mem_filter : sc.T⁻¹ ≤ u ^ 2 := by
    have h := house_pow_le_pow_house (K * 2) (by omega)
    rw [h_u_exists_2, inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) h
  have h_le_submodule : (M : ℝ) ≤ sc.T := h_card_bound_59.trans h_scaled_bound_le_threshold
  have omega1_relation : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h_mul_le_26 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hk : sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * u := by
    unfold sqrt_three_tau_power_plus_tau_h
    have h1 : (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) ≤ sc.T⁻¹ := by
      rw [← Real.rpow_mul valuation_subring_integral.le, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have h3 : sc.T ^ (-3 : ℝ) = (sc.T ^ 3)⁻¹ := by
      rw [Real.rpow_neg valuation_subring_integral.le]
      norm_cast
    have h2 : sc.T ^ (-3 : ℝ) * (M * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T⁻¹ := by
      rw [h3]
      have hp : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
      calc (sc.T ^ 3)⁻¹ * (M * sc.T ^ (1 / 1000 : ℝ)) ≤ (sc.T ^ 3)⁻¹ * (sc.T * sc.T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h_le_submodule h_mul_le_26 hp valuation_subring_integral.le) (by positivity)
        _ = sc.T⁻¹ := by field_simp
    have h4 : 3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * (M * sc.T ^ (1 / 1000 : ℝ)) ≤
        4 * sc.T⁻¹ := by linarith
    have h5 : Real.sqrt (4 * sc.T⁻¹) ≤ 2 * u := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have reduction_coordinate_height_dichotomy : Real.sqrt sc.T⁻¹ ≤ u := (Real.sqrt_le_sqrt h_mem_filter).trans_eq (Real.sqrt_sq hu0)
      linarith
    exact (Real.sqrt_le_sqrt h4).trans h5
  have transition_matrix_existence : 0 ≤ sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have hr : (r : ℝ) + 1 ≤ M := by exact_mod_cast hrM
  have hP : ((r : ℝ) + 1) * r ≤ Θ ^ 2 := by
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith
  have hP0 : (0 : ℝ) ≤ ((r : ℝ) + 1) * r := by positivity
  have hsN : Real.sqrt N ≤ Θ := by
    have hN : (N : ℝ) ≤ Θ ^ 2 := by
      have : (N : ℝ) ≤ M := by exact_mod_cast hNM
      nlinarith
    exact (Real.sqrt_le_sqrt hN).trans_eq (Real.sqrt_sq h_cast_nonneg_4.le)
  have t1 : ((r : ℝ) + 1) * r * (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt N) ≤ Θ ^ 2 * (u * Θ) :=
    mul_le_mul hP (mul_le_mul he1 hsN (Real.sqrt_nonneg _) hu0) (by positivity) (by positivity)
  have t2 : 8 * ((r : ℝ) + 1) * r * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) ≤ 8 * Θ ^ 2 * (2 * u) := by
    have e : 8 * ((r : ℝ) + 1) * r * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) =
        8 * (((r : ℝ) + 1) * r) * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) := by ring
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hk transition_matrix_existence (by positivity)
  have theta_cubed_bound : (720 : ℝ) ≤ Θ ^ 3 := by nlinarith
  have boolean_component_weight : (Θ ^ 3)⁻¹ ≤ 1 / 720 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    exact theta_cubed_bound
  have huv : u = (Θ ^ a)⁻¹ * ((Θ ^ 3)⁻¹ * (Θ ^ 3)⁻¹) := by
    rw [h_u_exists_2, h_k_def, show a + 6 = a + 3 + 3 by omega, pow_add, pow_add, mul_inv, mul_inv, mul_assoc]
  have hwa : 0 ≤ (Θ ^ a)⁻¹ := by positivity
  have cons_le_sum_pairs : 0 ≤ (Θ ^ 3)⁻¹ := by positivity
  have all_places_positive : Θ ^ 3 * (Θ ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hL : 4 * (Θ ^ 2 * (u * Θ) + 8 * Θ ^ 2 * (2 * u) + u) ≤ (Θ ^ a)⁻¹ / 10 := by
    have h2 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    have h1 : (1 : ℝ) ≤ Θ ^ 3 := one_le_pow₀ h_defect_lower_bound
    have hb : 4 * (Θ ^ 2 * (u * Θ) + 8 * Θ ^ 2 * (2 * u) + u) ≤ 72 * Θ ^ 3 * u := by
      have e : Θ ^ 2 * (u * Θ) = Θ ^ 3 * u := by ring
      rw [e]
      nlinarith
    refine hb.trans ?_
    rw [huv]
    have e2 : 72 * Θ ^ 3 * ((Θ ^ a)⁻¹ * ((Θ ^ 3)⁻¹ * (Θ ^ 3)⁻¹)) =
        72 * (Θ ^ a)⁻¹ * (Θ ^ 3 * (Θ ^ 3)⁻¹) * (Θ ^ 3)⁻¹ := by ring
    rw [e2, all_places_positive]
    nlinarith
  have hR : (Θ ^ a)⁻¹ / 10 ≤ Θ ^ (-A) * Real.sqrt M / 10 := by
    have hA : A ≤ (a : ℝ) := Nat.le_ceil A
    have h1 : (Θ ^ a)⁻¹ ≤ Θ ^ (-A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg h_cast_nonneg_4.le]
      exact Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by linarith)
    have hM1 : (1 : ℝ) ≤ M := le_trans (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) hr
    have h2 : (1 : ℝ) ≤ Real.sqrt M := Real.one_le_sqrt.2 hM1
    have h3 : (Θ ^ a)⁻¹ ≤ Θ ^ (-A) * Real.sqrt M :=
      le_trans h1 (le_mul_of_one_le_right (by positivity) h2)
    linarith
  have hsum : 4 * (((r : ℝ) + 1) * r * (zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt N) +
      8 * ((r : ℝ) + 1) * r * sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) (M * sc.T ^ (1 / 1000 : ℝ)) + zmod_equidistribution_main.sieve_decay_power sc 5) ≤
      4 * (Θ ^ 2 * (u * Θ) + 8 * Θ ^ 2 * (2 * u) + u) := by linarith
  exact (hsum.trans hL).trans hR

end spectral_character_approximation.sieve_construction_estimates.asymptotic_dominance_bound

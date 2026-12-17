module

public import Proofs.weight_sieve_construction
public import Proofs.sieve_certificate
public import Proofs.frequency_window_major_arc
public import Proofs.spectral_frame_parameters
public import Proofs.zmod_sieve_equidistribution
public import Proofs.diophantine_sieve_frames
public import Proofs.sieve_support_threshold
public import Proofs.bounded_integer_exponential
public import Proofs.analytic_bounds_large_t
public import Proofs.analytic_inequality_chain_2
public import Proofs.analytic_param_estimates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.extension_existence_and_fiber_construction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

theorem sieve_main_estimate_sieve_approximation_existence : ∀ c₀ : ℕ, ∃ h_threshold : ℕ, ∀ power_bound_property : ℝ, 0 < power_bound_property → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce →
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (sc : sieve_parameter_context) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → sc.n = n → threshold_conditions c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → parameter_conditions η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ power_bound_property * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    (0 ≤ o + sc.T ^ (-(19 / 20 : ℝ)) ∧ o + sc.T ^ (-(19 / 20 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ 2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5 ∧ 2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 1 ∧ 0 ≤ 2 * δ + zmod_equidistribution_main.sieve_decay_power sc 5 ∧ N * D ≤ h * sc.T) ∧
      (1 ≤ (Θ ^ 5 * Real.sqrt N) ∧ (Θ ^ 5 * Real.sqrt N) ≤ sc.T ∧ 0 ≤ (N * D + h) ∧ (N * D + h) ≤ h * sc.T ∧ 0 ≤ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧ (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ≤ ((2 * Θ) ^ 10)⁻¹ ∧
        0 ≤ (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5 + zmod_equidistribution_main.sieve_decay_power sc 6) ∧ (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5 + zmod_equidistribution_main.sieve_decay_power sc 6) ≤ 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      (N * D + h) - N * ∑ i : σ₀, sum_of_integrals sc.n ((grid_function_type.exists_J_prime_halved (g (Sum.inr i))).iterative_join h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5 + zmod_equidistribution_main.sieve_decay_power sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      (N * D + h) - N * ∑ i : σ₀, sum_of_integrals sc.n ((grid_function_type.exists_J_prime_halved (g (Sum.inr i))).iterative_join h η) *
          (Real.log ((2 ^ side : ℕ) : ℝ) - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
            (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * h * (20 * (2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5 + zmod_equidistribution_main.sieve_decay_power sc 6) * sc.n * (side * Real.log 2) ^ 2 + 10 / (side * Real.log 2)) + sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N * D - N * h * (∑ i : σ₀, grid_function_type.wt (grid_function_type.exists_J_prime_halved (g (Sum.inr i))) η m 0 (log_threshold_exponent η)) * (side * Real.log 2) +
          C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ∧
      2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N ∧
      (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      ((2 * ε + zmod_equidistribution_main.sieve_decay_power sc 5 + zmod_equidistribution_main.sieve_decay_power sc 6) + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) ≤
        (C * ε + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      (2 * δ + zmod_equidistribution_main.sieve_decay_power sc 5 + zmod_equidistribution_main.sieve_decay_power sc 6) * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N)) ≤
        (C * δ + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card (σ₁ × Fin N)) ∧
      Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T ∧
      0 ≤ (side * Real.log 2) ∧ 0 ≤ Real.log sc.T := by
  intro c₀
  refine ⟨0, fun power_bound_property hKc => ⟨70 + 2 * Real.sqrt power_bound_property, by linarith [Real.sqrt_nonneg power_bound_property], fun ce _ =>
    ⟨max (2 * c₀ + 1) (max 20000 ⌈1000 * Real.sqrt power_bound_property⌉₊), fun c hc => ?_⟩⟩⟩
  intro Θ B x sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hSE hsn main_implication supported_by_k_3 hmn h_ball_bound_2 hgm kt_bound h_extra_12 h_meet_step h_sqrt_le_theta_2
    depth_bound_hypothesis h_eta_minus_inv_ne_zero hD h_nonneg_product_15 hε0 epsilon_minus_one_mem h_o_nonneg h_eq_image hδ extension_defect threshold_bound_indexing_construction
  subst hsn
  have h_nu_eval : 20000 ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans hc)
  have hc₀ : 2 * c₀ + 1 ≤ c := (le_max_left _ _).trans hc
  have h_alg_map_in_e : 1000 * Real.sqrt power_bound_property ≤ c :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hΘ := main_implication.ge
  have h_scaled_bound_le_threshold := main_implication.pow_le
  have h_cc_nonzero := main_implication.coeff_at_shifted_index
  have h_sc_lower_bound : (100 : ℝ) ^ c ≤ sc.T := (pow_le_pow_left₀ (by norm_num) hΘ c).trans h_scaled_bound_le_threshold
  have analytic_approx : 1 ≤ sc.T := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 100)).trans h_sc_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hh := hSE.t_pow_le_h
  have norm_le_one_2 : 1 ≤ h := (one_le_pow₀ analytic_approx).trans hh
  have log_bound_16 : Real.log sc.T ≤ Θ := by
    refine le_trans (Real.log_le_log valuation_subring_integral ?_) main_implication.hT
    nlinarith
  have hx : 1 < x := by
    by_contra hx
    push_neg at hx
    have h1 : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hx)
    have := hSE.n_le_two_en
    have := main_implication.h_threshold_8
    omega
  have h_prod_ne_zero : x ≤ sc.T ^ (1 / (c : ℝ)) := by
    have hc0 : c ≠ 0 := by omega
    calc x = (x ^ c) ^ (1 / (c : ℝ)) := by
            rw [one_div, Real.pow_rpow_inv_natCast (by linarith) hc0]
      _ ≤ sc.T ^ (1 / (c : ℝ)) := Real.rpow_le_rpow (by positivity) hSE.sc_T_lower_bound (by positivity)
  have norm_eq_self_2 : (sc.n : ℝ) ≤ 2 * sc.T ^ (1 / (c : ℝ)) := by
    have h1 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hSE.n_le_two_en
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  set z : ℝ := (side : ℝ) * Real.log 2 with hz
  have side_ge_one : 1 ≤ side := by
    by_contra hs
    have norm_nonneg_z : z = 0 := by rw [hz, show side = 0 by omega]; simp
    rw [norm_nonneg_z, Real.zero_rpow (by norm_num)] at h_eta_minus_inv_ne_zero
    linarith
  have coordinate_satisfies_H : Real.log 2 ≤ z := by
    rw [hz]
    exact le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) (by exact_mod_cast side_ge_one)
  have norm_nonneg_z : 0 ≤ z := (Real.log_nonneg (by norm_num)).trans coordinate_satisfies_H
  have hM1 : 1 ≤ (Fintype.card (σ₁ ⊕ σ₀) : ℝ) := by
    have : 0 < Fintype.card (σ₁ ⊕ σ₀) := Fintype.card_pos
    exact_mod_cast this
  have hM₁ : 1 ≤ (Fintype.card σ₁ : ℝ) := by
    have : 0 < Fintype.card σ₁ := Fintype.card_pos
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ (by linarith)).trans h_extra_12
  set S : ℝ := ∑ i : σ₀, grid_function_type.wt (grid_function_type.exists_J_prime_halved (g (Sum.inr i))) η m 0 (log_threshold_exponent η) with h_s_def_2
  have hwt : ∀ i : σ₀, 0 ≤ grid_function_type.wt (grid_function_type.exists_J_prime_halved (g (Sum.inr i))) η m 0 (log_threshold_exponent η) ∧
      grid_function_type.wt (grid_function_type.exists_J_prime_halved (g (Sum.inr i))) η m 0 (log_threshold_exponent η) ≤ m := fun i =>
    spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.wt_at_threshold_le_m h_cc_nonzero (main_implication.eta_le_s_neg_three.trans (by norm_num)) fun j k => by
      simp only [grid_function_type.exists_J_prime_halved]; split_ifs <;> norm_num
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => (hwt i).1
  have hSM : S ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
    calc S ≤ ∑ _i : σ₀, (m : ℝ) := Finset.sum_le_sum fun i _ => (hwt i).2
      _ = Fintype.card σ₀ * m := by simp
      _ ≤ Fintype.card (σ₁ ⊕ σ₀) * sc.n := by
          have h1 : Fintype.card σ₀ ≤ Fintype.card (σ₁ ⊕ σ₀) := by rw [Fintype.card_sum]; omega
          have h2 : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
          exact mul_le_mul (by exact_mod_cast h1) h2 (by positivity) (by positivity)
  have h_gamma_bound_3 : ∑ i : σ₀, sum_of_integrals sc.n ((grid_function_type.exists_J_prime_halved (g (Sum.inr i))).iterative_join h η) = h * S := by
    rw [h_s_def_2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.evaluation_identity_diophantine_sieve_existence (by linarith) h_cc_nonzero hmn
      (support_finite_window h_cc_nonzero (hgm _) (h_ball_bound_2 _))
  have l_ne_one : Real.log ((2 ^ side : ℕ) : ℝ) = z := by
    rw [hz, Nat.cast_pow, Real.log_pow]; norm_num
  have linear_le_tower : Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) = 5 * sc.n * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have h_witness_37 : Real.log ((2 ^ (side + 2 * sc.n) : ℕ) : ℝ) = z + 2 * sc.n * Real.log 2 := by
    rw [hz, Nat.cast_pow, Real.log_pow]; push_cast; ring
  have card_cast_mul : (((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ)) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    push_cast; ring
  have h_card_product_2 : ((Fintype.card (σ₁ × Fin N) : ℕ) : ℝ) = (Fintype.card σ₁ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_card_product : ((Fintype.card ((σ₁ ⊕ σ₀) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ₁ ⊕ σ₀) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [l_ne_one, linear_le_tower, h_witness_37, ← Finset.sum_mul, h_gamma_bound_3, card_cast_mul, h_card_product_2, h_card_product]
  simp only [zmod_equidistribution_main.sieve_decay_power]
  have proportional_to_algebraic := analytic_bounds_large_parameters.analytic_bounds_for_large_T (n := sc.n) (M := Fintype.card (σ₁ ⊕ σ₀)) h_nu_eval h_sc_lower_bound hΘ h_scaled_bound_le_threshold hh hN1 h_meet_step
    main_implication.names log_bound_16 h_sqrt_le_theta_2 norm_eq_self_2 hD h_nonneg_product_15 hε0 epsilon_minus_one_mem h_o_nonneg h_eq_image hδ extension_defect
  have PB := analytic_bounds_large_parameters.main_inequality_chain_analytic_bounds_large_parameters (c₀ := c₀) (M := Fintype.card (σ₁ ⊕ σ₀)) (C := 70 + 2 * Real.sqrt power_bound_property)
    h_nu_eval hc₀ h_sc_lower_bound hΘ h_scaled_bound_le_threshold hh hN1 h_meet_step hM1 main_implication.names coordinate_satisfies_H h_sqrt_le_theta_2 norm_eq_self_2 supported_by_k_3 hD h_nonneg_product_15 hε0 epsilon_minus_one_mem hS0 hSM
    (by linarith [Real.sqrt_nonneg power_bound_property])
  have expressible_by_small_circuit := analytic_bounds_large_parameters.combined_estimates (M := Fintype.card (σ₁ ⊕ σ₀)) (M₁ := Fintype.card σ₁)
    (C := 70 + 2 * Real.sqrt power_bound_property) h_nu_eval h_sc_lower_bound hΘ h_scaled_bound_le_threshold hN1 main_implication.names hM₁ hKc kt_bound log_bound_16 hε0 hδ
    (by linarith [Real.sqrt_nonneg power_bound_property]) (by linarith [Real.sqrt_nonneg power_bound_property]) h_alg_map_in_e
  exact ⟨proportional_to_algebraic.1, proportional_to_algebraic.2.1, proportional_to_algebraic.2.2.1, proportional_to_algebraic.2.2.2.1, PB.1, PB.2, expressible_by_small_circuit.1, proportional_to_algebraic.2.2.2.2.1, expressible_by_small_circuit.2.1, expressible_by_small_circuit.2.2,
    proportional_to_algebraic.2.2.2.2.2.1, norm_nonneg_z, proportional_to_algebraic.2.2.2.2.2.2⟩

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.extension_existence_and_fiber_construction

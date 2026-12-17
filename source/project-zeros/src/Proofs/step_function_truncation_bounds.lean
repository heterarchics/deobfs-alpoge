module

public import Proofs.sieve_predicate_ops

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.step_function_truncation_transform

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair
theorem exists_natural_log_bound {x lo : ℝ} (hx : 1 ≤ x) :
    ∃ Q : ℕ, 0 < Q ∧ x ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ max (Real.log x) lo + Real.log 2 := by
  set M := max x (Real.exp lo) with hM
  have hM1 : 1 ≤ M := le_trans hx (le_max_left _ _)
  have omega1_relation : 0 < M := by linarith
  refine ⟨⌈M⌉₊, Nat.ceil_pos.mpr omega1_relation, (le_max_left _ _).trans (Nat.le_ceil _), ?_, ?_⟩
  · have hQ : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    have := Real.log_le_log (Real.exp_pos lo) hQ
    rwa [Real.log_exp] at this
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one omega1_relation.le
      linarith
    have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr omega1_relation
    have w_bound_2 : Real.log M ≤ max (Real.log x) lo := by
      rcases le_total x (Real.exp lo) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]; exact le_max_right _ _
      · rw [hM, max_eq_left h]; exact le_max_left _ _
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hc0 hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) omega1_relation.ne'
      _ ≤ max (Real.log x) lo + Real.log 2 := by linarith

theorem hundred_s_log_S_le_half_S {S₁ s : ℝ} (hS : 10 ^ 9 ≤ S₁) (hs : 0 ≤ s) (pfaffian_as_determinant_of_submatrix : s ^ 2 ≤ S₁) :
    100 * s * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  set u := Real.sqrt S₁ with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have h_u_le_pow13 : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have transcendence_basis_implies_intermediate_field_generation : s ≤ u := by
    have := Real.sqrt_le_sqrt pfaffian_as_determinant_of_submatrix
    rwa [Real.sqrt_sq hs] at this
  have hu1 : 31622 ≤ u := by nlinarith
  have nonvanishing_log_representation : Real.log S₁ = 2 * Real.log u := by
    rw [← h_u_le_pow13, Real.log_pow]; push_cast; ring
  have linear_le_tower := Real.log_two_lt_d9
  have hlu : Real.log u ≤ 10 * Real.log 2 + (u / 1024 - 1) := by
    have hu' : 0 < u / 1024 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hu'
    have e : Real.log u = Real.log 1024 + Real.log (u / 1024) := by
      rw [← Real.log_mul (by norm_num) hu'.ne']; congr 1; ring
    have e2 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have half_exp_bound : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have h_deep_component : 400 * Real.log u ≤ u := by linarith
  rw [nonvanishing_log_representation]
  nlinarith [mul_le_mul_of_nonneg_right transcendence_basis_implies_intermediate_field_generation half_exp_bound, mul_le_mul_of_nonneg_left h_deep_component hu0]

theorem log_delta_s_bound_by_log_S {S₁ radius_val s θ : ℝ} (hS : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ radius_val) (hδ1 : radius_val ≤ 1)
    (hs1 : 1 ≤ s) (hsS : s ≤ S₁) (hθ : θ ≤ 1) :
    20 * θ * s * (1 + Real.log (s / radius_val)) + 1 ≤ 100 * s * Real.log S₁ := by
  have hS0 : 0 < S₁ := by linarith
  have h_delta_nonneg_3 : 0 < radius_val := lt_of_lt_of_le (by positivity) hδ
  have hs0 : 0 < s := by linarith
  have complexification_tensor_lift : 1 ≤ Real.log S₁ := by
    have he : Real.exp 1 ≤ S₁ := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h_log_card_bound_5 : Real.log s ≤ Real.log S₁ := Real.log_le_log hs0 hsS
  have h_log_neg_le : -Real.log S₁ ≤ Real.log radius_val := by
    have := Real.log_le_log (by positivity) hδ
    rw [one_div, Real.log_inv] at this
    exact this
  have theorem_aux : Real.log (s / radius_val) = Real.log s - Real.log radius_val := Real.log_div hs0.ne' h_delta_nonneg_3.ne'
  have l_pos : 0 ≤ 1 + Real.log (s / radius_val) := by
    have h1 : 1 ≤ s / radius_val := (one_le_div h_delta_nonneg_3).mpr (hδ1.trans hs1)
    have := Real.log_nonneg h1
    linarith
  have h_lo : 1 + Real.log (s / radius_val) ≤ 1 + 2 * Real.log S₁ := by rw [theorem_aux]; linarith
  have h1 : θ * (s * (1 + Real.log (s / radius_val))) ≤ s * (1 + Real.log (s / radius_val)) := by
    rcases le_total 0 θ with h0 | h0
    · exact mul_le_of_le_one_left (mul_nonneg hs0.le l_pos) hθ
    · have : θ * (s * (1 + Real.log (s / radius_val))) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (mul_nonneg hs0.le l_pos)
      linarith [mul_nonneg hs0.le l_pos]
  have h2 : s * (1 + Real.log (s / radius_val)) ≤ s * (1 + 2 * Real.log S₁) := mul_le_mul_of_nonneg_left h_lo hs0.le
  have h3 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0.le complexification_tensor_lift
  have e : 20 * θ * s * (1 + Real.log (s / radius_val)) = 20 * (θ * (s * (1 + Real.log (s / radius_val)))) := by ring
  have e2 : s * (1 + 2 * Real.log S₁) = s + 2 * (s * Real.log S₁) := by ring
  have eval_rename_sum_inr_eq_aeval_map : 100 * s * Real.log S₁ = 100 * (s * Real.log S₁) := by ring
  rw [e, eval_rename_sum_inr_eq_aeval_map]
  linarith

theorem min_truncation_preserves_property_step_function_truncation_transform {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (h_theta_param_2 : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) :
    grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => min (P j k) θ) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := h_theta_param_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact min_le_min_right _ (h1 k hij)
  · intro j k
    exact (min_le_left _ _).trans (h2 j k)
  · intro j k hj
    simp only [h3 j k hj]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  · intro j k kernel_nonzero_2
    apply h4 j k
    intro h0
    apply kernel_nonzero_2
    simp only [h0]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))

theorem averaged_truncation_preserves_property {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (h_theta_param_2 : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) :
    grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := h_theta_param_2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
  · intro j k
    have hp := h2 j k
    have hm : min (P j k) θ ≤ 1 := (min_le_left _ _).trans hp
    calc (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · intro j k hj
    simp [h3 j k hj]
  · intro j k kernel_nonzero_2
    apply h4 j k
    intro h0
    apply kernel_nonzero_2
    simp [h0]

theorem shifted_kernel_eq_subtraction (P : grid_function_type) (h η : ℝ) (θ : ℝ≥0) :
    grid_function_type.iterative_join (fun j k => P j k - θ) h η = fun j μ => P.iterative_join h η j μ - θ := by
  funext j μ
  simp only [grid_function_type.iterative_join]
  split_ifs
  · rfl
  · exact (zero_tsub θ).symm

theorem min_commutes_with_transform (P : grid_function_type) (h η : ℝ) (θ : ℝ≥0) :
    grid_function_type.iterative_join (fun j k => min (P j k) θ) h η = fun j μ => min (P.iterative_join h η j μ) θ := by
  funext j μ
  simp only [grid_function_type.iterative_join]
  split_ifs
  · rfl
  · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm

theorem midpoint_linear (P : grid_function_type) (h η : ℝ) (θ : ℝ≥0) :
    grid_function_type.iterative_join (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (P.iterative_join h η + fun j μ => min (P.iterative_join h η j μ) θ) := by
  funext j μ
  simp only [grid_function_type.iterative_join, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp

theorem sieve_auxiliary_monotone_in_k {sc : sieve_parameter_context} (analytic_approx : 1 ≤ sc.T) {i j : ℕ} (hij : i ≤ j) : zmod_equidistribution_main.sieve_decay_power sc i ≤ zmod_equidistribution_main.sieve_decay_power sc j := by
  unfold zmod_equidistribution_main.sieve_decay_power
  apply Real.rpow_le_rpow_of_exponent_le analytic_approx
  have : (1 / 3 : ℝ) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  linarith

theorem box_card_log_bound {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {z : ℝ}
    (hqz : ∀ α, Real.log (q α) ≤ z) : Real.log (Fintype.card (spectral_character_approximation.canonical_submodule_pair.Box q)) ≤ Fintype.card σ * z := by
  have hpos : ∀ α, (q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (q α)
  simp only [spectral_character_approximation.canonical_submodule_pair.Box, Fintype.card_pi, ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => hpos α)]
  calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqz α
    _ = Fintype.card σ * z := by simp

theorem triangle_like_inequality {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) : zmod_equidistribution_main.sieve_decay_power sc 3 + zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h13 : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := sieve_auxiliary_monotone_in_k analytic_approx (by norm_num)
  set x := sc.T ^ ((8 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : 2 ≤ x := by
    have h_x_le_pow8 : x ^ (243 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
    by_contra h_finite_family
    have hlt : x < 2 := lt_of_not_ge h_finite_family
    have h1 : x ^ (243 : ℕ) < 2 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ analytic_approx (by norm_num)
    have h3 : (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
    have h5 : sc.T ^ (8 : ℕ) < sc.T ^ (8 : ℕ) :=
      calc sc.T ^ (8 : ℕ) = x ^ (243 : ℕ) := h_x_le_pow8.symm
        _ < 2 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := h4
        _ ≤ sc.T ^ (8 : ℕ) := h2
    exact lt_irrefl _ h5
  have bounded_height_and_index_main_implication : zmod_equidistribution_main.sieve_decay_power sc 5 = x * zmod_equidistribution_main.sieve_decay_power sc 3 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [hx, ← Real.rpow_add valuation_subring_integral]
    norm_num
  have h3 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  rw [bounded_height_and_index_main_implication]
  nlinarith

end spectral_character_approximation.step_function_truncation_transform

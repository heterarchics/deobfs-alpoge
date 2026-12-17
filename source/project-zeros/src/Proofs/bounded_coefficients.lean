module
public import Proofs.residue_sieve_approximation
public import Proofs.approximate_covering_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.bounded_coefficient_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure

theorem bounded_coeff_monotone_increasing {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {r r' o o' : ℝ}
    (h : matrix_word_data.approximable_by_ball y r o) (hr : r ≤ r') (ho : o ≤ o') : matrix_word_data.approximable_by_ball y r' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, step_function_threshold_probabilistic_independence_bounds.mono hu hr, hd.trans ho⟩

theorem bounded_coeff_pi_mul {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {F : ∀ α, approximation_data_field_sieve_construction w (Γ α)} {r o : ℝ} (h : ∀ α, matrix_word_data.approximable_by_ball (F α) r o) :
    matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.iInf_mem_x F) (Fintype.card σ * r) (Fintype.card σ * o) := by
  intro X hX
  have proper_analytic_action_4 : ∀ α, uniform_random_variable fun ω => X ω α := fun α => ((indep_pi_iff (E := fun α ω => X ω α)).mp hX).1 α
  have hl : ∀ x ∈ ((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α),
      ∃ u : w.A.M.F, step_function_threshold_probabilistic_independence_bounds u r ∧ dist u x ≤ o := by
    intro x hx
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp hx
    exact h α _ (proper_analytic_action_4 α)
  obtain ⟨u, hu, hd⟩ := spectral_character_approximation.morphism_structure.approximate_cover_sum_bound _ hl
  have hlen : (((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α).length : ℝ) =
      Fintype.card σ := by
    simp
  rw [hlen] at hu hd
  exact ⟨u, hu, hd⟩

theorem bounded_coeff_smul_add {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {r r' o o' : ℝ}
    (ρ : ℝ≥0) (hy : matrix_word_data.approximable_by_ball y r o) (hp : matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Γ) 1) r' o') :
    matrix_word_data.approximable_by_ball (matrix_word_data.perturbed_element_construction ρ id y) (r + ρ * r') (o + ρ * o') := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := hy X hX
  obtain ⟨u', hu', hd'⟩ := hp X hX
  refine ⟨u ⊞₂ ρ • u', hu.box (hu'.smul ρ), ?_⟩
  have h_d_prime_le_six_d : dist u' (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o)) ≤ o' := by
    have : (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := Γ) 1).Y X = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X := one_smul _ _
    rw [this] at hd'
    exact hd'
  have h1 : dist (ρ • u') (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => id (X o)) ≤ ρ * o' := by
    rw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left h_d_prime_le_six_d ρ.2
  exact (normed_smul_metric_space.op_lipschitz _ _ _ _).trans (add_le_add hd h1)

theorem bounded_coeff_encoding_map {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)}
    (hinj : Function.Injective (lifted_eval 𝓔 N)) {pairwise_ord_bounded : ℝ} (h1 : 1 ≤ pairwise_ord_bounded)
    (hR : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (h_sigma_8 : κ * (m + 1) * Real.log (3 * pairwise_ord_bounded) ≤ σ ^ 2) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := lifted_state 𝓔 N) 1) (20 * σ * (1 + Real.log (σ / δ))) δ := by
  intro X hX
  obtain ⟨y, hy, h_directed, -⟩ := rational_approximation_of_family w.f_prime_additive (Z := X) hX.1 hσ hδ hδ₁
    ((injective_evaluation_entropy_bound.entropy_log_bound_injective_evaluation_entropy_bound hinj h1 hR X hX).trans h_sigma_8)
  refine ⟨y, hy.range, ?_⟩
  have : (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := lifted_state 𝓔 N) 1).Y X = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X := one_smul _ _
  rw [this]
  exact h_directed


set_option maxHeartbeats 800000 in
theorem bounded_coeff_triple_conclusion {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {c C : ℕ} (hc : 1 ≤ c) (hC : 1 ≤ C)
    {ε Θ : ℝ} {m κ N : ℕ} [NeZero N] (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (hm : 1 ≤ m) (h_m_le_theta : (m : ℝ) ≤ Θ) (kappa_le_theta : (κ : ℝ) ≤ Θ) (hΘ : 100 ≤ Θ) (h_c_le_theta : (C : ℝ) ≤ Θ)
    (theta_power_le_sc : Θ ^ c ≤ sc.T)
    (hN : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N) (log_bound_26 : Real.log N ≤ Θ)
    {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} (hinj : Function.Injective (lifted_eval 𝓔 N))
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    {ϖ : ℝ≥0} (hϖ : 0 < (ϖ : ℝ)) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) :
    (∀ v : option_int_type, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) (R / ϖ)
        (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    (∀ (v : option_int_type) (ρ' : ℕ), (ρ' : ℝ) ≤ 4 * Θ →
        matrix_word_data.approximable_by_ball (matrix_word_data.perturbed_element_construction (ρ' : ℝ≥0) id (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval 𝓔 N)))) (R / ϖ)
          (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := lifted_state 𝓔 N) 1) (R / ϖ) (8 * Θ * (sc.T ^ 10)⁻¹) := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have spectrum_map_comp : (1 : ℝ) ≤ C := by exact_mod_cast (by omega : 1 ≤ C)
  have h_kappa_ge_one : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have h_one_le_2 : (1 : ℝ) ≤ κ := by exact_mod_cast h_kappa_ge_one
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_card_le_m : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_one_le_2 hm1
  have c_plus_eps_pos : (1 : ℝ) ≤ (C : ℝ) / ε := by
    rw [le_div_iff₀ hε]; linarith
  have h_degree_le_n : sc.T ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ c_plus_eps_pos) (one_le_pow₀ h_card_le_m)
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have h4 : sc.T ^ c ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c :=
      le_mul_of_one_le_left (by positivity) h1
    linarith
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by linarith
  have h_log_abs_norm : Real.log sc.T ≤ Θ := (Real.log_le_log valuation_subring_integral h_degree_le_n).trans log_bound_26
  have log_bound_15 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos h_cast_nonneg_4
  have log_nonneg_15 : 0 ≤ Real.log Θ := Real.log_nonneg h_defect_lower_bound
  obtain ⟨pairwise_ord_bounded, h_lifted_eval_bound⟩ : ∃ r : ℝ, r = N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := ⟨_, rfl⟩
  rw [← h_lifted_eval_bound] at log_height_upper_bound_height_bounds_and_monotonicity
  have index_membership : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ spectrum_map_comp
  have h_one_le_pow_9 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ h_card_le_m
  have pairwise_ord_bounded_ge_one : 1 ≤ pairwise_ord_bounded := by
    have : (1 : ℝ) ≤ N := by linarith
    rw [h_lifted_eval_bound]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this index_membership) h_one_le_pow_9
  have h_log_bound_74 : Real.log (3 * pairwise_ord_bounded) ≤ 2 + Θ + 3 * Θ * Real.log Θ := by
    have e1 : Real.log (3 * pairwise_ord_bounded) = Real.log 3 + Real.log N + m * Real.log C + C * Real.log ((κ : ℝ) * m) := by
      rw [h_lifted_eval_bound, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    have e2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have eval_rename_sum_inr_eq_aeval_map : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
      mul_le_mul h_m_le_theta (Real.log_le_log (by linarith) h_c_le_theta) (Real.log_nonneg spectrum_map_comp) h_cast_nonneg_4.le
    have bounded_rational_projection_from_linear_map : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) := by
      have : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rw [← Real.log_rpow h_cast_nonneg_4, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact Real.log_le_log (by linarith) (by nlinarith)
      exact mul_le_mul h_c_le_theta this (Real.log_nonneg h_card_le_m) h_cast_nonneg_4.le
    rw [e1]; nlinarith
  obtain ⟨σ, sigma_def⟩ : ∃ s : ℝ, s = 2 * Θ ^ 2 := ⟨_, rfl⟩
  have h_sigma_exists : 0 < σ := by rw [sigma_def]; positivity
  have hσ : 1 ≤ σ := by rw [sigma_def]; nlinarith
  have h_sigma_8 : (κ : ℝ) * (m + 1) * Real.log (3 * pairwise_ord_bounded) ≤ σ ^ 2 := by
    have h_last_bound_3 : 0 ≤ Real.log (3 * pairwise_ord_bounded) := Real.log_nonneg (by linarith)
    have ceiling_quotient_formula : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul kappa_le_theta (by linarith) (by positivity) (by positivity)
    have degree_formula_local_embedding_approximation : Real.log (3 * pairwise_ord_bounded) ≤ 3 * Θ ^ 2 := by
      have q_bracket_bound : 3 * Θ * Real.log Θ ≤ 3 * Θ * (Θ - 1) := mul_le_mul_of_nonneg_left log_bound_15 (by positivity)
      have pm_identity : 3 * Θ * (Θ - 1) = 3 * Θ ^ 2 - 3 * Θ := by ring
      linarith
    have unit_shift_lemma : (κ : ℝ) * (m + 1) * Real.log (3 * pairwise_ord_bounded) ≤ Θ * (Θ + 1) * (3 * Θ ^ 2) :=
      mul_le_mul ceiling_quotient_formula degree_formula_local_embedding_approximation h_last_bound_3 (by positivity)
    have pair_four_eq_neg_2 : Θ * (Θ + 1) * (3 * Θ ^ 2) ≤ σ ^ 2 := by
      have q_bracket_bound : 3 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have pm_identity : Θ * (Θ + 1) * (3 * Θ ^ 2) = 3 * Θ ^ 4 + 3 * Θ ^ 3 := by ring
      have ev_negation_identity : σ ^ 2 = 4 * Θ ^ 4 := by rw [sigma_def]; ring
      have four_arg_typed_product : Θ * Θ ^ 3 = Θ ^ 4 := by ring
      linarith
    linarith
  obtain ⟨δ, h_det_eq_6⟩ : ∃ d : ℝ, d = (sc.T ^ 10)⁻¹ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_det_eq_6]; positivity
  have hδ₁ : δ ≤ 1 := by rw [h_det_eq_6]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hL : Real.log (σ / δ) ≤ 12 * Θ := by
    have : Real.log (σ / δ) = Real.log σ + 10 * Real.log sc.T := by
      rw [Real.log_div h_sigma_exists.ne' hδ.ne', h_det_eq_6, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [this]
    have hs : Real.log σ ≤ 2 * Θ := by
      rw [sigma_def, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast; nlinarith
    linarith only [hs, h_log_abs_norm]
  have l_pos : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hA : 20 * σ * (1 + Real.log (σ / δ)) ≤ 520 * Θ ^ 3 := by
    have : 1 + Real.log (σ / δ) ≤ 13 * Θ := by linarith
    calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (13 * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 520 * Θ ^ 3 := by rw [sigma_def]; ring
  have h_poly_coeff_nonneg : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := mul_nonneg (by linarith) (by linarith)
  have theta_pow_bound : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    linarith
  have h_det_norm_lower_bound : 4160 * Θ ^ 4 ≤ Θ ^ 8 := by
    have h4 : (4160 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 4]
    have : Θ ^ 8 = Θ ^ 4 * Θ ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have h_delta_nonneg_2 : 0 ≤ δ := hδ.le
  have threshold_le_u : ∀ v : option_int_type, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (make_filter_object (w := w) m v (lifted_eval 𝓔 N)))
      (2080 * Θ ^ 4) (4 * Θ * δ) := by
    intro v
    have h := spectral_character_approximation.morphism_structure.covering_bound_from_injective_finset (w := w) hinj pairwise_ord_bounded_ge_one log_height_upper_bound_height_bounds_and_monotonicity v (mk_renaming_perm v) hσ h_sigma_8 hδ hδ₁
    have h_aeval_eq_submodule : ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mk_renaming_perm]
    have h_nonneg_cast_2 : (0 : ℝ) ≤ ((mk_renaming_perm v : ℝ≥0) : ℝ) := (mk_renaming_perm v).2
    refine bounded_coeff_monotone_increasing h ?_ ?_
    · have degree_formula_local_embedding_approximation : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (520 * Θ ^ 3) :=
        mul_le_mul h_m_le_theta hA h_poly_coeff_nonneg h_cast_nonneg_4.le
      have unit_shift_lemma : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (520 * Θ ^ 3)) :=
        mul_le_mul h_aeval_eq_submodule degree_formula_local_embedding_approximation (by positivity) (by norm_num)
      nlinarith
    · have ceiling_quotient_formula : (m : ℝ) * δ ≤ Θ * δ := mul_le_mul_of_nonneg_right h_m_le_theta h_delta_nonneg_2
      have : ((mk_renaming_perm v : ℝ≥0) : ℝ) * (m * δ) ≤ 4 * (Θ * δ) := mul_le_mul h_aeval_eq_submodule ceiling_quotient_formula (by positivity) (by norm_num)
      linarith
  have coeff_in_filter_shifted : matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := lifted_state 𝓔 N) 1) (520 * Θ ^ 3) δ :=
    bounded_coeff_monotone_increasing (bounded_coeff_encoding_map (w := w) hinj pairwise_ord_bounded_ge_one log_height_upper_bound_height_bounds_and_monotonicity hσ h_sigma_8 hδ hδ₁) hA le_rfl
  have delta_le_scaled : δ ≤ 8 * Θ * δ := by nlinarith
  rw [← h_det_eq_6]
  have theta_pow_four_pos : 0 < Θ ^ 4 := pow_pos h_cast_nonneg_4 4
  refine ⟨fun v => bounded_coeff_monotone_increasing (threshold_le_u v) (by linarith) (by nlinarith), fun v ρ' h_one_le_rho_2 => ?_,
    bounded_coeff_monotone_increasing coeff_in_filter_shifted (by nlinarith [pow_pos h_cast_nonneg_4 3]) delta_le_scaled⟩
  have h := bounded_coeff_smul_add (ρ' : ℝ≥0) (threshold_le_u v) coeff_in_filter_shifted
  have h_delta_bound_3 : (0 : ℝ) ≤ ρ' := by positivity
  refine bounded_coeff_monotone_increasing h ?_ ?_
  · have : ((ρ' : ℝ≥0) : ℝ) * (520 * Θ ^ 3) ≤ 4 * Θ * (520 * Θ ^ 3) := by
      push_cast; exact mul_le_mul_of_nonneg_right h_one_le_rho_2 (by positivity)
    nlinarith
  · have : ((ρ' : ℝ≥0) : ℝ) * δ ≤ 4 * Θ * δ := by
      push_cast; exact mul_le_mul_of_nonneg_right h_one_le_rho_2 h_delta_nonneg_2
    linarith

end spectral_character_approximation.bounded_coefficient_properties

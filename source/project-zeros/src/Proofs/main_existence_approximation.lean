module

public import Proofs.zeta_approximation_bundle
public import Proofs.spectral_frame_parameters
public import Proofs.lwe_rounding_error
public import Proofs.zeta_approximation_sieve
public import Proofs.iterative_zeta_existence
public import Proofs.admissible_function_sieve
public import Proofs.predicate_height_bounds
public import Proofs.reindex_box_product
public import Proofs.sieve_iteration_step
public import Proofs.sqrt_sum_error_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.extension_existence_and_fiber_construction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

theorem main_existence_and_approximation (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → grid_function_type) (U : ℝ),
    iterative_zeta_approximation_assembly.main_hypothesis_bundle_iterative_zeta_approximation_assembly ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : approximation_data_admissible_function_sieve w sc h η P (fun _ => 2 ^ e) D R o ε,
      zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α => (P α).iterative_join h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ y : approximation_data_field_sieve_construction w (∀ k : τ × Fin N, ZMod (2 ^ e)),
      shift_invariance_bounds y (Θ ^ 5 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.field_sieve_data sc (2 ^ e) ((P α).iterative_join h η)) (X : product_finite_type → ∀ k : τ × Fin N, ZMod (2 ^ e)), uniform_random_variable X →
        dist (y.Y X) (w.build_mf_from_j_x N J fun k ω => X ω k) ≤
          (ε + zmod_equidistribution_main.sieve_decay_power sc 6) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      zmod_equidistribution_main.lwe_rounding_error_bound sc (fun k : τ × Fin N => (P k.1).iterative_join h η) y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + zmod_equidistribution_main.sieve_decay_power sc 6) := by
  obtain ⟨param_zero, H₁⟩ := sieve_iteration_step_2.sieve_iteration_step hH
  obtain ⟨term_coxbla, H₂⟩ := iterative_zeta_approximation_assembly.iterative_zeta_existence hH 0
  obtain ⟨h_composition, H₃⟩ := iterative_zeta_approximation_assembly.main_assembly_theorem_iterative_zeta_approximation_assembly 0
  refine ⟨max param_zero (max term_coxbla h_composition), fun ce hce => ?_⟩
  obtain ⟨c₁, H₁'⟩ := H₁ ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, H₂'⟩ := H₂ ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_h3_bound⟩ := H₃ ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max c₁ (max c₂ c₃), fun c hc => ?_⟩
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 h_nonneg_product_15 r_nonneg h_poly_eval_zero_2 h_o_nonneg h_bound_127 hε0 epsilon_minus_one_mem h_delta_nonneg_3 hU s h_valuation_iff
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le (pow_pos valuation_subring_integral _) hN.transcendental_adjoin_dedekind_finite.t_pow_le_h
  obtain ⟨main_hypothesis_implies_conclusion_main_hypothesis_bundle, -⟩ := h_h3_bound c (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ
    M N e P (fun _ => e) U height_bound_with_discriminant_height_and_lattice_definitions hN.step.coeff_at_shifted_index (by linarith [hN.step.eta_le_s_neg_three]) hN
  obtain ⟨-, -, -, lin_indep, h_pow_ineq_5, h_six_q_pow_pos, -⟩ :=
    H₂' c (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) Θ B x w sc h η n m τ M N e P (fun _ => e) U hN
  obtain ⟨s', h_s_prime, h_step_result_2⟩ := H₁' c (le_trans (le_max_left _ _) hc) Θ B x w sc h η n m τ M N e P U hN hD0 h_nonneg_product_15 r_nonneg
    h_poly_eval_zero_2 h_o_nonneg h_bound_127 hε0 epsilon_minus_one_mem h_delta_nonneg_3 hU s h_valuation_iff
  have hQ : ∀ α, ∃ (Q : ℕ) (_ : NeZero Q), ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Nonempty (w.field_sieve_data sc Q ((P α).iterative_join h η)) := fun α =>
    ⟨2 ^ (e + 2 * sc.n), inferInstance, (h_pow_ineq_5 α).1, (h_pow_ineq_5 α).2.2.2,
      lin_indep α (2 ^ (e + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))⟩
  have h_frac_tail_bound : 2 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have h2 : 2 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg valuation_subring_integral.le, ← Real.sqrt_eq_rpow, div_le_iff₀ valuation_subring_integral]
      have hs : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt valuation_subring_integral.le
      have h_nonzero_action : 10 ≤ Real.sqrt sc.T := by
        rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [sc.sc_T_lower_bound])
      have h_sqrt_pos_2 : 0 < Real.sqrt sc.T := by linarith
      have h_mul_le_26 : (Real.sqrt sc.T)⁻¹ * sc.T = Real.sqrt sc.T := by
        rw [inv_mul_eq_div, div_eq_iff h_sqrt_pos_2.ne']
        exact hs.symm
      rw [h_mul_le_26]
      linarith
    linarith
  have h_le_tail : o₁ sc ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  refine ⟨reindex_box_product.reindex_boxed_vector N s.y, ?_, fun J X hX => ?_, ?_⟩
  · have := predicate_preserved_under_map (matrix_word_data.equiv_is_valid (reindex_box_product.swap_pi_equiv N τ (2 ^ e))) s'.rat
    rw [h_s_prime] at this
    exact this
  · refine (sqrt_sum_approximation_error.approximation_error_bound_sqrt_sum_approximation_error main_hypothesis_implies_conclusion_main_hypothesis_bundle N s hε0 (h_six_q_pow_pos (Classical.arbitrary τ)) hQ J X hX).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · have := reindex_box_product.reindex_preserves_scatter_bound (p := fun α => (P α).iterative_join h η) h_step_result_2
    rw [h_s_prime] at this
    exact mono_in_U_delta le_rfl (by linarith) this

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.extension_existence_and_fiber_construction

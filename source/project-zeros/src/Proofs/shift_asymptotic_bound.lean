module
public import Proofs.bootstrap_iteration
public import Proofs.diophantine_approximation_2
public import Proofs.large_sieve_bound
public import Proofs.step_function_evaluation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

theorem equality_preserves_Y_field {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (e : a = b)
    (J : w.field_sieve_data sc q a) : (e ▸ J).Y = J.Y := by
  subst e
  rfl

theorem shift_invariance_of_transformed_function (f : ℤ → ℕ) (k' : ℕ) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (k₀ : ℤ) :
    grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f (k + k₀) - k') h η =
      grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f k - k') (h * Real.exp (-(k₀ * η))) η := by
  have e1 : (grid_function_type.exists_J_prime_halved fun k => f (k + k₀) - k') = grid_function_type.shift (grid_function_type.exists_J_prime_halved fun k => f k - k') (-k₀) := by
    funext j k
    simp [grid_function_type.shift, grid_function_type.exists_J_prime_halved, sub_neg_eq_add]
  have e2 : h * Real.exp (-(k₀ * η)) = h * Real.exp (((-k₀ : ℤ) : ℝ) * η) := by
    push_cast; ring_nf
  rw [e1, e2, grid_function_type.evaluation_shift_commutes _ hh hη]

theorem main_asymptotic_bound_sieve_bootstrap_existence : ∃ c₄ : ℕ, ∀ (A a₄ : ℝ) (ce cS box_theta_transform : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ box_theta_transform → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc sc' : sieve_parameter_context) (h : ℝ) (k₀ : ℤ), mirror_pair_structure box_theta_transform B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → zmod_equidistribution_main.sieve_condition sc' →
      sieve_certificate_structure ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → initial_construction_property w sc' (h * Real.exp (-(k₀ * η))) η cS →
      (∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), decreasing_truncated_sequence_prop n p → ∀ J : w.field_sieve_data sc q p,
        ∃ J' : w.field_sieve_data sc' q p, J'.Y = J.Y) →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ true_side_finset cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → parameter_conditions η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ true_side_finset → (2 : ℝ) ^ true_side_finset ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      total_weight_bound_gap_condition_sieve_construction (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (step_function_two_values e₀ true_side_finset) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      main_construction_type w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (step_function_two_values e₀ true_side_finset) E ρ o ε →
      ∀ J : ∀ α : Fin N × Fin n × Fin M',
          w.field_sieve_data sc q (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => g α.1 (k + k₀) - α.2.1) h η),
        w.multi_sieve_quality J R D (x ^ (-A)) := by
  obtain ⟨c₀, hS⟩ := sieve_support_decay_approximation.main_diophantine_approximation_proved
  refine ⟨c₀, fun A a₄ ce cS box_theta_transform hce mat_vec_eq_delta B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hS c₀ le_rfl A a₄ ce cS box_theta_transform hce mat_vec_eq_delta B
  refine ⟨x₀, fun x hx η hη eta_bound n hn hnx w sc sc' h k₀ graded_ring_inst hk₀ h_witness_22 hn' hT' hY' coroot_commutes_with_other_e h_omega_tends_zero hSE hSup left_kernel_of_one_minus_eps q _ integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one
    r N M' g e₀ true_side_finset cF E ρ o ε D R hr1 hr hN hM' he₀ hNM intro_hypothesis_6 hg nonvanishing_log_representation h_log_ineq_4 h_log_le_5 h_e_eq_zero fourier_parity h_delta_bound_3 rho_cont_diff h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem hD hR st J
    X hX => ?_⟩
  obtain ⟨hlq, h_gamma_bound_3, hsup, D₁, R₁, o₁, ε₁, obtain_extra_2, hR₁, h_sum_bound_3, ⟨s⟩⟩ :=
    hx₀ x hx η hη eta_bound n hn hnx w sc sc' h k₀ graded_ring_inst hk₀ h_witness_22 hn' hT' hY' coroot_commutes_with_other_e h_omega_tends_zero hSE hSup q integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one
      r N M' g e₀ true_side_finset cF E ρ o ε D R hr1 hr hN hM' he₀ hNM intro_hypothesis_6 hg nonvanishing_log_representation h_log_ineq_4 h_log_le_5 h_e_eq_zero fourier_parity h_delta_bound_3 rho_cont_diff h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem hD hR st
  have hh : 0 < h := lt_of_lt_of_le (pow_pos (by linarith [sc.sc_T_lower_bound]) _) graded_ring_inst.t_pow_le_h
  have hT := fun α : Fin N × Fin n × Fin M' => left_kernel_of_one_minus_eps q _ (h_gamma_bound_3 α) (J α)
  choose J' hJ' using hT
  let h_approx_field : ∀ α : Fin N × Fin n × Fin M',
      w.field_sieve_data sc' q ((grid_function_type.exists_J_prime_halved fun k => g α.1 k - α.2.1).iterative_join (h * Real.exp (-(k₀ * η))) η) :=
    fun α => shift_invariance_of_transformed_function (g α.1) α.2.1 hh hη k₀ ▸ J' α
  have y_field_eq : ∀ α, (h_approx_field α).Y = (J α).Y := fun α => (equality_preserves_Y_field _ _).trans (hJ' α)
  have key := sieve_support_decay_approximation.large_sieve_holds s h_omega_tends_zero hlq hsup obtain_extra_2 hR₁ h_approx_field X hX
  have h_build_mf_eq : w.multi_sieve_apply J X = w.multi_sieve_apply h_approx_field X := by
    unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
    congr 1
    funext α
    rw [y_field_eq α]
  rw [h_build_mf_eq]
  exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ key le_rfl le_rfl h_sum_bound_3

end spectral_character_approximation.sieve_bootstrap_existence

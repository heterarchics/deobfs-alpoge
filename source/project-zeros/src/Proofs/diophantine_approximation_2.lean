module
public import Proofs.bootstrap_iteration
public import Proofs.sieve_support_decay
public import Proofs.main_decay_statement
public import Proofs.sum_decomposition_metric

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence.sieve_support_decay_approximation
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_bootstrap_existence

def main_diophantine_approximation_statement_sieve_support_decay_approximation : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS box_theta_transform : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ box_theta_transform → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc sc' : sieve_parameter_context) (h : ℝ) (k₀ : ℤ), mirror_pair_structure box_theta_transform B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → zmod_equidistribution_main.sieve_condition sc' →
      sieve_certificate_structure ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → initial_construction_property w sc' (h * Real.exp (-(k₀ * η))) η cS →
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
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', decreasing_truncated_sequence_prop n ((grid_function_type.exists_J_prime_halved fun k => g α.1 (k + k₀) - α.2.1).iterative_join h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.field_sieve_data sc' Q ((grid_function_type.exists_J_prime_halved fun k => g α.1 k - α.2.1).iterative_join (h * Real.exp (-(k₀ * η))) η))) ∧
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧
        o₁ + ε₁ * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) + 2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤ x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (approximation_data_admissible_function_sieve w sc' (h * Real.exp (-(k₀ * η))) η
          (fun α : Fin N × Fin n × Fin M' => grid_function_type.exists_J_prime_halved fun k => g α.1 k - α.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

def fin_sum_equiv_split (N r n M' : ℕ) (hr : r ≤ n) :
    (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin (n - r) × Fin M') ≃ Fin N × Fin n × Fin M' where
  toFun := Sum.elim (fun a => (a.1, ⟨a.2.1, by have := a.2.1.2; omega⟩, a.2.2))
    (fun b => (b.1, ⟨r + b.2.1, by have := b.2.1.2; omega⟩, b.2.2))
  invFun := fun c => if hc : (c.2.1 : ℕ) < r then Sum.inl (c.1, ⟨c.2.1, hc⟩, c.2.2)
    else Sum.inr (c.1, ⟨c.2.1 - r, by have := c.2.1.2; omega⟩, c.2.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, j, u⟩)
    · simp [k.2]
    · have hj : ¬ (r + (j : ℕ) < r) := by omega
      simp [hj]
  right_inv := by
    rintro ⟨t, k, u⟩
    by_cases hc : (k : ℕ) < r
    · simp [hc]
    · simp only [hc, dite_false, Sum.elim_inr]
      refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
      simp only
      omega

theorem main_diophantine_approximation_proved : main_diophantine_approximation_statement_sieve_support_decay_approximation := by
  obtain ⟨c₁, hF⟩ := main_existence_result_sieve_support_decay_approximation
  obtain ⟨c₂, hM⟩ := main_decay_holds
  refine ⟨max c₁ c₂, fun c₄ hc₄ A a₄ ce cS box_theta_transform hce mat_vec_eq_delta B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF c₄ (le_of_max_le_left hc₄) A a₄ ce cS box_theta_transform hce mat_vec_eq_delta B
  obtain ⟨x₂, hx₂⟩ := hM c₄ (le_of_max_le_right hc₄) A a₄ ce cS box_theta_transform hce mat_vec_eq_delta B
  refine ⟨max x₁ x₂, fun x hx η hη eta_bound n hn hnx w sc sc' h k₀ graded_ring_inst hk₀ h_witness_22 hn' hT' hY' coroot_commutes_with_other_e h_omega_tends_zero hSE hSup q _ integral_valued_implies_bounded_denominator
    norm_inv_two_rat_le_one r N M' g e₀ true_side_finset cF E ρ o ε D R hr1 hr hN hM' he₀ hNM intro_hypothesis_6 hg nonvanishing_log_representation h_log_ineq_4 h_log_le_5 h_e_eq_zero fourier_parity h_delta_bound_3 rho_cont_diff h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem hD
    hR st => ?_⟩
  obtain ⟨hlq, h_gamma_bound_3, h_move_eq_2, hcell⟩ := hx₁ x (le_of_max_le_left hx) η hη eta_bound n hn hnx w sc sc' h k₀ graded_ring_inst hk₀ h_witness_22
    hn' hT' hY' coroot_commutes_with_other_e h_omega_tends_zero hSE hSup q integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one r N M' g e₀ true_side_finset cF E ρ o ε D R hr1 hr hN hM' he₀ hNM intro_hypothesis_6 hg nonvanishing_log_representation h_log_ineq_4
    h_log_le_5 h_e_eq_zero fourier_parity h_delta_bound_3 rho_cont_diff h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem hD hR st
  obtain ⟨D₁, R₁, o₁, ε₁, obtain_extra_2, hR₁, hε₁, h_sum_bound_3, ⟨s⟩⟩ := hx₂ x (le_of_max_le_right hx) η hη eta_bound n hn hnx w sc sc' h k₀
    graded_ring_inst hk₀ h_witness_22 hn' hT' hY' coroot_commutes_with_other_e h_omega_tends_zero hSE hSup q integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one r N M' g e₀ true_side_finset cF E ρ o ε D R hr1 hr hN hM' he₀ hNM intro_hypothesis_6 hg
    nonvanishing_log_representation h_log_ineq_4 h_log_le_5 h_e_eq_zero fourier_parity h_delta_bound_3 rho_cont_diff h_o_nonneg h_eq_image hε0 epsilon_minus_one_mem hD hR st
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ (b : Fin N × Fin (n - r) × Fin M') (j : ℕ) (k : ℤ),
      (grid_function_type.exists_J_prime_halved fun k => g (fin_sum_equiv_split N r n M' hr (Sum.inr b)).1 k -
        ((fin_sum_equiv_split N r n M' hr (Sum.inr b)).2.1 : ℕ)) j k = 0 := by
    intro b j k
    have := hg b.1 k
    show (if j < g b.1 k - (r + (b.2.1 : ℕ)) then (1 : ℝ≥0) else 0) = 0
    rw [if_neg (by omega)]
  refine ⟨hlq, h_gamma_bound_3, h_move_eq_2, D₁, R₁, o₁,
    ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T, obtain_extra_2, hR₁, h_sum_bound_3, ?_⟩
  exact sum_decomposition_property_holds (fin_sum_equiv_split N r n M' hr)
    (P := fun α : Fin N × Fin n × Fin M' => grid_function_type.exists_J_prime_halved fun k => g α.1 k - α.2.1) h_omega_tends_zero hlq hε₁ house_zero_eq_zero_house_function_and_theta_polynomials
    (fun b => hcell _ (Nat.le_add_right r _)) s

end spectral_character_approximation.sieve_bootstrap_existence.sieve_support_decay_approximation

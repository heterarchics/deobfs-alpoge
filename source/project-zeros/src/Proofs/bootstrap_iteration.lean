module
public import Proofs.iterative_construction_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

def bootstrap_condition (c₁ c₂ : ℝ) (c : ℕ) : Prop :=
  ∀ Θ : ℝ, 10 ^ 9 ≤ Θ →
    ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
      (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ),
    m ≤ sc.n → parameter_conditions η f → (∀ ℓ k, f ℓ k ≤ m) →
    (∀ s ≤ m, e s ≤ e' s) → e' 0 = e 0 →
    Θ ^ c₂ ≤ 2 ^ G → (∀ s < m, e s + G + 1 ≤ e (s + 1)) →
    (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2 →
    (∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ) → ρ ≤ Θ → 0 ≤ E → E ≤ Θ → ε ≤ Θ ^ (-c₂) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 →
    (∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)) →
    (∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)) →
    2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo → lo ≤ 3 * Θ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ δ →
    2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U →
    0 ≤ zc → zc ≤ lo → zeta_root_condition w sc h η m 0 (log_threshold_exponent η) lo (U + 30 * Real.log sc.T) zc →
    filter_condition_structure c Θ sc h η (Fintype.card Λ * (m + 1)) → (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : main_construction_type w sc h η m f e E ρ o ε,
      ∃ S' : main_construction_type w sc h η m f e' (E + 1 / Θ) (Θ ^ 3) (2 * o + sc.T⁻¹) (Θ ^ (-c₁)),
        zmod_equidistribution_main.lwe_rounding_error_bound sc (evaluate_weight_function h η m f) S.y lo U δ →
          zmod_equidistribution_main.lwe_rounding_error_bound sc (evaluate_weight_function h η m f) S'.y lo (U - Θ ^ 3) (2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η))

theorem bootstrap_condition_monotone_in_c2 {c₁ c₂ c₂' : ℝ} {c : ℕ} (hc : c₂ ≤ c₂') (hG : bootstrap_condition c₁ c₂ c) : bootstrap_condition c₁ c₂' c := by
  intro Θ hΘ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r h_ackermann_bound a_pow_le_a_pow h_pow_le_pow_3 h_iterate_bound
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  exact hG Θ hΘ w sc h η m Λ f e e' G E ρ o ε lo U δ zc a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A
    ((Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound hc).trans iterate_ack_four_le_ack_six) a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r h_ackermann_bound a_pow_le_a_pow h_pow_le_pow_3
    (h_iterate_bound.trans (Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (neg_le_neg hc)))

theorem existence_of_bootstrap_parameters (hG : prop_iterative_step) (c₁ : ℝ) : ∃ (c₂ : ℝ) (c : ℕ), 0 ≤ c₂ ∧ bootstrap_condition c₁ c₂ c := by
  obtain ⟨c₂, c, h⟩ := hG c₁
  exact ⟨max c₂ 0, c, le_max_right _ _, bootstrap_condition_monotone_in_c2 (le_max_left _ _) h⟩

def initial_construction_property (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (cS : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ sc.n → ∀ lo U : ℝ, ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ lo → U ≤ sc.T / 4 →
    zeta_root_condition w sc h η m 0 (log_threshold_exponent η) lo U (m * Real.log 5 + cS * Real.log sc.T)

def step_function_two_values (e₀ E : ℕ) : ℕ → ℕ := fun s => if s = 0 then e₀ else E

end spectral_character_approximation.sieve_bootstrap_existence

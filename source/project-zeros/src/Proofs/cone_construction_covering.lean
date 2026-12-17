module
public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
import Proofs.equidistribution_cone_inclusion
import Proofs.cone_construction_equidistribution
import Proofs.scale_reduction_transfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution
open spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

def main_construction_existence_cone_construction_equidistribution : Prop := ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∃ (Q q₁ : ℕ) (_ : NeZero Q) (_ : NeZero q₁) (ξ : approximation_data_field_sieve_construction w (∀ _ : Unit × Fin (m + 1), ZMod Q))
      (y : approximation_data_field_sieve_construction w (∀ _ : Unit × Fin (m + 1), ZMod q₁)) (τ' δ ε o Z : ℝ),
      100 ≤ Z ∧ Z ^ 1000000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ Z ∧ sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ ∧
      0 < τ' ∧ τ' ≤ sc.τ ∧ 10 * sc.Y ^ sc.n ≤ τ' * q₁ ∧ Real.log q₁ ≤ Z ∧
      (q₁ : ℝ) ≤ τ' * Q ∧ Real.log Q ≤ Z ∧
      ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z ∧ (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z ∧
      Le zmod_shift_add ξ (approximation_data_field_sieve_construction.cycle_add (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Unit × Fin (m + 1) => approximation_data_field_sieve_construction.scaled_cycle ((5 * r - k : ℕ) : ℝ≥0)) y) δ ∧
      o ≤ sc.T ^ (-(1 / 400 : ℝ)) ∧ matrix_word_data.shift_invariance_bounds ξ (sc.G ^ 5) (sc.G ^ 31) o ∧ matrix_word_data.shift_invariance_bounds y (sc.G ^ 5) (sc.G ^ 31) o ∧
      approximation_condition_sieve_approximation sc τ' ξ (build_W_prime_M_F_from_E sc.n ϖ m k g f) ε ∧
      approximation_condition_sieve_approximation sc τ' y (fun P E => if h : 7 ≤ (P : ℕ) then additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else 0) ε ∧
      2 * ε + zmod_equidistribution_main.sieve_decay_power sc 6 ≤ Θ ^ (-(A : ℝ)) ∧ δ + 4 * ε + 4 * o + zmod_equidistribution_main.sieve_decay_power sc 6 ≤ Θ ^ (-(A : ℝ))

theorem construction_implies_covering (construction_bound : main_construction_existence_cone_construction_equidistribution) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      sc.ω.weight_exception_sum_bound (Θ ^ (-(A : ℝ))) fun P =>
        approx_pair_shift_probabilistic_independence_bounds_2 (Θ ^ (-(A : ℝ))) (build_W_prime_M_F_from_E sc.n ϖ m k g f P) (build_cone_element_from (w := w) r m k sc.n g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P) := by
  obtain ⟨c₀, construction_bound⟩ := construction_bound
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c, hc⟩ := construction_bound ce hce A
  refine ⟨C, c, ?_⟩
  intro w sc g hR zero_le_w_mul_d hG h_omega_tends_zero h_pow_le_17 he Θ r m k hm main_conjunction_third_group_holds hrn r_le_theta hΘ h_scaled_bound_le_threshold h_sep hβ hη ϖ i₀ hi₀ h_archimedean_val hϖ f hf hft
  obtain ⟨Q, q₁, _, _, ξ, y, τ', δ, ε, o, Z, one_point_weighted_sum_probabilistic_independence_bounds, hZT, h_aux_11, hΛ, hτ, h_tendsto_5, integral_valued_implies_bounded_denominator, h_closure_ops, hQ, h_l_bound, hθ, h_derivation_in, hle, ho,
    h_xi_in_r, hyR, hξ, hy, epsilon_minus_one_mem, hε2⟩ := hc w sc g hR zero_le_w_mul_d hG h_omega_tends_zero h_pow_le_17 he Θ r m k hm main_conjunction_third_group_holds hrn r_le_theta hΘ h_scaled_bound_le_threshold h_sep hβ hη ϖ i₀
      hi₀ h_archimedean_val hϖ f hf hft
  have hmn' : m ≤ sc.n := by omega
  have h_in_subalgebra := fun P => eqv_of_cone_construction_equidistribution_3 (w := w) sc.n ϖ m k g hf P
  have h_y_witness := fun P => eqv_cone_construction (w := w) sc.n m hmn' g i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ P
  have hD := valuation_and_integral_element_tools.main_transfer_with_smoothing (σ := Unit × Fin (m + 1)) (Q := fun _ => Q) (q := fun _ => q₁) h_omega_tends_zero he hΛ one_point_weighted_sum_probabilistic_independence_bounds hZT
    h_aux_11 hτ h_tendsto_5 h_derivation_in (fun _ => integral_valued_implies_bounded_denominator) (fun _ => h_closure_ops) (fun _ => hQ) (fun _ => h_l_bound) _ hθ hle ho h_xi_in_r hyR h_in_subalgebra h_y_witness hξ hy
  have h_num_ne_zero : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hmn : m ≤ sc.n := by omega
  unfold prime_weight_structure.weight_exception_sum_bound at hD ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) (hD.trans epsilon_minus_one_mem)
  intro P
  simp only [Finset.mem_filter]
  refine fun ⟨h_weighted_homog_sum, h_find_spec⟩ => ⟨h_weighted_homog_sum, fun hP => h_find_spec ?_⟩
  by_cases h7 : 7 ≤ (P : ℕ)
  · refine from_cone_construction r m k sc.n g i₀ _ _ P h7 hmn ?_
    intro E E' hE
    have := hP E E' hE
    simp only [dif_pos h7] at this
    exact this.trans hε2
  · intro E E' hE
    simp only [build_W_prime_M_F_from_E, build_cone_element_from, dif_neg h7, dist_self]
    exact h_num_ne_zero.le

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution

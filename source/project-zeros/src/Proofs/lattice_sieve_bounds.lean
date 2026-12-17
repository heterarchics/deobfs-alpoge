module
public import Proofs.filter_cardinality_bounds
public import Proofs.lattice_sieve_approx
public import Proofs.lattice_sieve_bound
public import Proofs.free_lattice_independence
public import Proofs.additive_sieve_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem power_bound_from_exponent {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem log_power_inequality_lattice_sieve_indicator_bounds {Θ T : ℝ} {K : ℕ} (hΘ : 100 ≤ Θ) (hT : Θ ^ K ≤ T) (hK : 20000 ≤ K) :
    T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have j_inv_variant_div : Θ ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have h := power_bound_from_exponent (j := 10) (r := 2000) h_defect_lower_bound hT (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (by positivity) hT
  set x := T ^ (1 / 2000 : ℝ) with hx
  have hxpos : 0 < x := by positivity
  have hsq : T ^ (1 / 1000 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have nonvanishing_log_representation : Real.log x = 1 / 2000 * Real.log T := Real.log_rpow valuation_subring_integral _
  have rank_subset_le : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have h_det_norm_lower_bound : (42001 : ℝ) ≤ x :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 10)) j_inv_variant_div
  rw [hsq]
  nlinarith

theorem bounded_expression_upper_two {τ h : ℝ} (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hh : τ * h ≤ 1) : sqrt_three_tau_power_plus_tau_h τ h ≤ 2 := by
  unfold sqrt_three_tau_power_plus_tau_h
  have im_lower_bound_relaxation : τ ^ ((3 : ℝ) / 4) ≤ 1 := Real.rpow_le_one h_tau0_nonneg hτ₁ (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt (by linarith)

theorem scaled_coefficient_power_bound {sc : sieve_parameter_context} {k : ℕ} (hk : k ≤ 6) : zmod_equidistribution_main.sieve_decay_power sc k * sc.T ^ (1 / 2000 : ℝ) ≤ 1 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  unfold zmod_equidistribution_main.sieve_decay_power
  rw [← Real.rpow_add valuation_subring_integral]
  apply Real.rpow_le_one_of_one_le_of_nonpos analytic_approx
  have : (1 / 3 : ℝ) ^ 6 ≤ (1 / 3 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  norm_num at this ⊢
  linarith

theorem coefficient_in_unit_interval (sc : sieve_parameter_context) (k : ℕ) : 0 < zmod_equidistribution_main.sieve_decay_power sc k ∧ zmod_equidistribution_main.sieve_decay_power sc k ≤ 1 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  refine ⟨Real.rpow_pos_of_pos valuation_subring_integral _, Real.rpow_le_one_of_one_le_of_nonpos analytic_approx ?_⟩
  have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
  linarith

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem nonzero_implies_membership_in_interval_lattice_sieve_indicator_bounds {g : Parameters} {i₀ kl uniform_zero_bound k row j : ℕ} {μ : ℝ} (h : indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound), μ ∈ g.pairing_map i := by
  by_contra kernel_nonzero_2
  push_neg at kernel_nonzero_2
  apply h
  unfold indicator_sum_over_window
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · simp [Set.indicator, kernel_nonzero_2 i hi]
  · rfl

theorem existence_of_special_element_lattice_sieve_indicator_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {i₀ kl uniform_zero_bound m q : ℕ} [NeZero q] (hK : i₀ + uniform_zero_bound ≤ g.K)
    (hs : zeta_root_condition w sc g i₀ kl uniform_zero_bound m q) (d row : ℕ) :
    ∃ ζ : structure_with_cell_distance_bound w sc q (iterative_threshold_construction g i₀ kl uniform_zero_bound m d row), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
  obtain ⟨hst, hon, hle⟩ := properties_lattice_sieve_indicator_bounds (kl := kl) hK (n := m) le_rfl d row
  obtain ⟨-, -, height_zero_one_bound_2⟩ := indicator_properties_lattice_sieve_indicator_bounds (kl := kl) (row := row) hK (n := m) (k := m) le_rfl
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ kernel_nonzero_2 => ?_)).2
  · exact (hle j μ).trans (by rcases height_zero_one_bound_2 j μ with h | h <;> simp [h])
  · exact nonzero_implies_membership_in_interval_lattice_sieve_indicator_bounds fun h0 => kernel_nonzero_2 (le_antisymm ((hle j μ).trans h0.le) (by positivity))

theorem existence_with_beta_parameter {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {i₀ kl uniform_zero_bound m k q κ : ℕ} [NeZero q] (hK : i₀ + uniform_zero_bound ≤ g.K)
    (final_assembly_result : k ≤ m) (hs : zeta_root_condition w sc g i₀ kl uniform_zero_bound m q) (β : is_norm_on_R2 κ k) :
    ∃ ζ : structure_with_cell_distance_bound w sc q (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound β), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
  obtain ⟨hst, hon, height_zero_one_bound_2⟩ := indicator_properties_lattice_sieve_indicator_bounds (kl := kl) (row := β.2) hK (n := m) (k := k) final_assembly_result
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ kernel_nonzero_2 => nonzero_implies_membership_in_interval_lattice_sieve_indicator_bounds kernel_nonzero_2)).2
  rcases height_zero_one_bound_2 j μ with h | h <;> simp [eval_eq_indicator_sum, h]

theorem nonempty_under_log_constraints {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {i₀ kl uniform_zero_bound m k q κ : ℕ} [NeZero q] (hK : i₀ + uniform_zero_bound ≤ g.K)
    (final_assembly_result : k ≤ m) (hs : zeta_root_condition w sc g i₀ kl uniform_zero_bound m q) (β : is_norm_on_R2 κ k) (Q₀ : ℕ) [NeZero Q₀]
    (h₁ : sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀) (h₂ : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Nonempty (w.field_sieve_data sc Q₀ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound β)) := by
  obtain ⟨hst, hon, height_zero_one_bound_2⟩ := indicator_properties_lattice_sieve_indicator_bounds (kl := kl) (row := β.2) hK (n := m) (k := k) final_assembly_result
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ kernel_nonzero_2 => nonzero_implies_membership_in_interval_lattice_sieve_indicator_bounds kernel_nonzero_2)).1 Q₀ h₁ h₂
  rcases height_zero_one_bound_2 j μ with h | h <;> simp [eval_eq_indicator_sum, h]

theorem nat_cast_positive (n : ℕ) [NeZero n] : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)

theorem inductive_step_error_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {κ m N Q q' i₀ kl uniform_zero_bound : ℕ} [NeZero N] [NeZero Q]
    [NeZero q'] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {ξ : approximation_data_field_sieve_construction w (lifted_state 𝓔 N)} {δ₀ δ₁ S Λ e τ : ℝ}
    (hmn : m ≤ sc.n) (hK : i₀ + uniform_zero_bound ≤ g.K) (hT : zmod_equidistribution_main.sieve_condition sc)
    (sieve_card_bound : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_s_q_le_eta : zeta_root_condition w sc g i₀ kl uniform_zero_bound m Q) (hsq : zeta_root_condition w sc g i₀ kl uniform_zero_bound m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (hM : matrix_word_data.valuation_ordering_property ξ S Λ e) (h_tau0_nonneg : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hτ : ((κ * (m + 1) * q' : ℕ) : ℝ) ≤ τ * Q)
    (h0 : ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc Q (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le (shift_modular (𝓔 := 𝓔) (N₁ := Q)) ξ (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) δ₀)
    (hk : ∀ k, k < m → ∀ ζ : ∀ β : is_norm_on_R2 κ k, structure_with_cell_distance_bound w sc q' (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound β), (∀ β, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ β)) →
      Le (add_zmod_contribution (k := k) 𝓔 N (N₁ := q')) ξ
        (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle ((m - k : ℕ) : ℝ≥0)) (approximation_data_field_sieve_construction.smul ((4 * m + k : ℕ) : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β => (ζ β).toapproximation_data_field_sieve_construction)))
        δ₁) :
    ∀ d, d ≤ m → ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc Q (iterative_threshold_construction g i₀ kl uniform_zero_bound m d α.2), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le (shift_modular (𝓔 := 𝓔) (N₁ := Q)) ξ (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))
        (δ₀ + d * (δ₁ + e + Λ * sqrt_three_tau_power_plus_tau_h τ S + 2 * (5 * m * (zmod_equidistribution_main.sieve_decay_power sc 6 * √((κ * (m + 1) : ℕ) : ℝ))))) := by
  intro d
  induction d with
  | zero =>
    intro _ ζ hζ
    exact matrix_word_data.le_monotone_in_delta (h0 ζ hζ) (by simp)
  | succ d ih =>
    intro hd ζ hζ
    set k := m - (d + 1) with k_def
    have factorial_divisibility_preservation : k + (d + 1) = m := by omega
    have final_assembly_result : k < m := by omega
    choose ζ₁ hζ₁ using fun α : is_norm_on_R2 κ m => existence_of_special_element_lattice_sieve_indicator_bounds (kl := kl) hK h_s_q_le_eta d α.2
    choose ζ₂ hζ₂ using fun β : is_norm_on_R2 κ k => existence_with_beta_parameter (kl := kl) hK final_assembly_result.le hsq β
    have h_tau_fixed : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * Q := by
      refine le_trans ?_ hτ
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h1 := combined_le_bound (ih (by omega) ζ₁ hζ₁) (hk k final_assembly_result ζ₂ hζ₂) hM h_tau0_nonneg hτ₁ h_tau_fixed
    have h2 := matrix_word_data.le_approximate_triangle_y h1
      (main_approximation_existence_lattice_sieve_indicator_bounds factorial_divisibility_preservation hmn hK hT sieve_card_bound hcard h_s_q_le_eta hsq hq hQ ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ)
    refine matrix_word_data.le_monotone_in_delta h2 (le_of_eq ?_)
    push_cast
    ring

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

def main_construction_property_lattice_sieve_indicator_bounds (C c : ℕ) : Prop :=
  ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → zmod_equidistribution_main.sieve_condition sc →
    ∀ (ε Θ : ℝ) (r κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → r ≤ sc.n → (r : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
      ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ), kl ≤ i₀ → i₀ + uniform_zero_bound ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
    ∃ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (lifted_eval 𝓔 N) ∧
      (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        matrix_word_data.corner_distance_structure (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R) (matrix_word_data.perturbed_element_construction (5 * m : ℝ≥0) id (filter_refinement 𝓔 N ϖ R))
            (zmod_equidistribution_main.sieve_decay_power sc 6) ∧
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
          (∀ (α : is_norm_on_R2 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
            Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.field_sieve_data sc Q (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α))) →
          ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
            Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N ϖ R)
              (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) (C * r ^ 2 * √(ε * κ))

def rank_reduction_property (C₁ c₁ : ℕ) : Prop :=
  ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {ε Θ : ℝ} {κ m k N modulus_exponent_shifted q' : ℕ} [NeZero N] [NeZero modulus_exponent_shifted] [NeZero q']
      {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {finset_input : Finset (is_norm_on_R2 κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl uniform_zero_bound : ℕ} {δ : ℝ},
    main_hypothesis_bundle_main_sieve_estimate c sc g → zmod_equidistribution_main.sieve_condition sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (lifted_eval 𝓔 N) →
    (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (lifted_eval finset_input modulus_exponent_shifted) → finset_input.Nonempty →
    (∀ x α, |(lifted_eval finset_input modulus_exponent_shifted x α : ℝ)| ≤ modulus_exponent_shifted * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (modulus_exponent_shifted : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ modulus_exponent_shifted →
    matrix_word_data.valuation_ordering_property (filter_refinement (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (zmod_equidistribution_main.sieve_decay_power sc 7) →
    matrix_word_data.corner_distance_structure (filter_construction_sieve_constructions_2 (w := w) finset_input modulus_exponent_shifted ϖ R) (matrix_word_data.perturbed_element_construction (5 * k : ℝ≥0) id (filter_refinement finset_input modulus_exponent_shifted ϖ R)) (zmod_equidistribution_main.sieve_decay_power sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : is_norm_on_R2 κ k, structure_with_cell_distance_bound w sc q' (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound β), (∀ β, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ β)) →
    Le (shift_modular (𝓔 := finset_input) (N₁ := q')) (filter_refinement (w := w) finset_input modulus_exponent_shifted ϖ R)
      (approximation_data_field_sieve_construction.smul (5 * k : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β => (ζ β).toapproximation_data_field_sieve_construction)) δ →
    Le (add_zmod_contribution (k := k) 𝓔 N (N₁ := q')) (filter_refinement (w := w) 𝓔 N ϖ R)
      (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle ((m - k : ℕ) : ℝ≥0)) (approximation_data_field_sieve_construction.smul ((4 * m + k : ℕ) : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β => (ζ β).toapproximation_data_field_sieve_construction)))
      (C₁ * (δ + (m + 1) * zmod_equidistribution_main.sieve_decay_power sc 7))

theorem apply_rank_reduction {complex_valued_function cF consistency_on_inl nat_matrix_to_real C K₀ c : ℕ} (hFs : main_construction_property_lattice_sieve_indicator_bounds complex_valued_function cF) (hrank : rank_reduction_property consistency_on_inl nat_matrix_to_real)
    (hCF : complex_valued_function ≤ C) (cone_element_from_finset : consistency_on_inl ≤ C) (hcF : cF ≤ K₀) (hcR : nat_matrix_to_real ≤ K₀) (eval_sum_result : 10 ≤ K₀) (hKc : 2 * K₀ + 4 ≤ c)
    (spectrum_map_comp : (1 : ℝ) ≤ C) {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} (hR : main_hypothesis_bundle_main_sieve_estimate K₀ sc g)
    (h_option_equiv_eq : (g.β * sc.T) ^ cF ≤ sc.G) (h_g_bound_3 : sc.G ^ cF ≤ sc.ω.Λ) (hT : zmod_equidistribution_main.sieve_condition sc)
    {ε Θ : ℝ} {κ m k : ℕ} (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1 / 10) (hη : g.η ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (h_kappa_ge_one : (1 : ℝ) ≤ κ) (hmn : m ≤ sc.n) (h_m_le_theta : (m : ℝ) ≤ Θ) (kappa_le_theta : (κ : ℝ) ≤ Θ) (h_param_16 : ε⁻¹ ≤ Θ)
    (hY : Real.log sc.Y ≤ Θ) (hΘ : 100 ≤ Θ) (h_c_le_theta : (C : ℝ) ≤ Θ) (matroid_iso : Θ ^ K₀ ≤ sc.T)
    (theta_power_bound_2 : Θ ^ (1000 * C) ≤ sc.T) {ϖ : ℝ≥0} {i₀ kl uniform_zero_bound : ℕ} (exists_compatible_beta : kl ≤ i₀) (h_coeff_integrality : i₀ + uniform_zero_bound ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (val_lt_log : uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊)
    (kl_lower_bound : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) {N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)}
    (hinj : Function.Injective (lifted_eval 𝓔 N)) (log_height_upper_bound_height_bounds_and_monotonicity : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    (log_bound_26 : Real.log N ≤ Θ) (h_degree_le_n : sc.T ^ K₀ ≤ N) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ C ≤ R) (valuation_compat : (R : ℝ) ≤ ϖ * sc.T)
    (hM : matrix_word_data.valuation_ordering_property (filter_refinement (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (zmod_equidistribution_main.sieve_decay_power sc 7))
    {N₁ : ℕ} [NeZero N₁] (hN₁ : (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N)
    (ratio_pow_bound : ((complex_valued_function : ℝ) / ε) ^ k * sc.T ^ cF ≤ N₁) (hs : zeta_root_condition w sc g i₀ kl uniform_zero_bound m N₁)
    (from_membership : 1 ≤ k) (final_assembly_result : k < m)
    (ζ : ∀ β : is_norm_on_R2 κ k, structure_with_cell_distance_bound w sc N₁ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound β)) (hζ : ∀ β, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ β)) :
    Le (add_zmod_contribution (k := k) 𝓔 N (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N ϖ R)
      (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle ((m - k : ℕ) : ℝ≥0)) (approximation_data_field_sieve_construction.smul ((4 * m + k : ℕ) : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β => (ζ β).toapproximation_data_field_sieve_construction)))
      (consistency_on_inl * ((complex_valued_function : ℝ) * (k : ℝ) ^ 2 * √(ε * κ) + (m + 1) * zmod_equidistribution_main.sieve_decay_power sc 7)) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have height_eq_one_when_in_ring : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have height_of_finite_family_nonneg : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr valuation_subring_integral).ne'
  have height_of_pair_u_one : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one valuation_subring_integral.le
    rw [← ht] at h
    nlinarith only [h, sc.sc_T_lower_bound]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ valuation_subring_integral.le height_eq_one_when_in_ring a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) height_of_pair_u_one a⟩
  obtain ⟨modulus_exponent_shifted, h_cast_left⟩ : ∃ modulus_exponent_shifted : ℕ, modulus_exponent_shifted = N₁ * t ^ K₀ := ⟨_, rfl⟩
  haveI : NeZero modulus_exponent_shifted := ⟨by rw [h_cast_left]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ height_of_finite_family_nonneg)⟩
  have h_n1_t_bound : (N₁ : ℝ) * sc.T ^ K₀ ≤ modulus_exponent_shifted := by
    rw [h_cast_left]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).1 (by positivity)
  have h_bound_58 : (modulus_exponent_shifted : ℝ) ≤ N₁ * sc.T ^ (2 * K₀) := by
    rw [h_cast_left]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have h_km_pos : (k : ℝ) ≤ m := by exact_mod_cast final_assembly_result.le
  have h_k_ge_one_3 : (1 : ℝ) ≤ k := by exact_mod_cast from_membership
  have h_kappa_trans : (1 : ℝ) ≤ (κ : ℝ) * k := one_le_mul_of_one_le_of_one_le h_kappa_ge_one h_k_ge_one_3
  have h_filter_times_t4_le_n : (modulus_exponent_shifted : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N := by
    calc (modulus_exponent_shifted : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4
        ≤ (N₁ * sc.T ^ (2 * K₀)) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 := by
          gcongr <;> first | exact spectrum_map_comp | exact final_assembly_result.le | omega
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ (2 * K₀ + 4) := by ring
      _ ≤ (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          gcongr <;> first | exact analytic_approx | omega
      _ ≤ N := hN₁
  have h_le_n : (modulus_exponent_shifted : ℝ) ≤ N := by
    refine le_trans ?_ h_filter_times_t4_le_n
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ spectrum_map_comp) (one_le_pow₀ h_kappa_trans))
        (one_le_pow₀ analytic_approx)
    calc (modulus_exponent_shifted : ℝ) ≤ (modulus_exponent_shifted : ℝ) * ((C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = (modulus_exponent_shifted : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := by ring
  have h_log_le_theta : Real.log modulus_exponent_shifted ≤ Θ := (Real.log_le_log (nat_cast_positive modulus_exponent_shifted) h_le_n).trans log_bound_26
  have h_scaled_bound_4 : ((complex_valued_function : ℝ) / ε) ^ k * sc.T ^ cF ≤ modulus_exponent_shifted :=
    ratio_pow_bound.trans (le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx)) h_n1_t_bound)
  have h_cf_le_theta : (complex_valued_function : ℝ) ≤ Θ := le_trans (by exact_mod_cast hCF) h_c_le_theta
  have h_theta_pow_le_3 : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound hcF).trans matroid_iso
  obtain ⟨finset_input, h_sieve, kernel_nonzero, h_size_ge_one, sieve_estimate⟩ := hFs w sc g (additive_combinatorics_sieve.main_hypothesis_bundle_main_sieve_estimate.mono hcF hR) h_option_equiv_eq h_g_bound_3 hT ε Θ k κ hε epsilon_minus_one_mem hη hκ
    (final_assembly_result.le.trans hmn) (h_km_pos.trans h_m_le_theta) kappa_le_theta h_param_16 hY hΘ h_cf_le_theta h_theta_pow_le_3 ϖ i₀ kl uniform_zero_bound exists_compatible_beta h_coeff_integrality hϖ val_lt_log kl_lower_bound modulus_exponent_shifted h_scaled_bound_4 h_log_le_theta k from_membership
    le_rfl
  have h_weight_times_theta : (ϖ : ℝ) * Θ ^ complex_valued_function ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_defect_lower_bound hCF) ϖ.2) hR1
  obtain ⟨witness_pair, h_second_6⟩ := sieve_estimate R h_weight_times_theta valuation_compat
  have h_scale_bound_5 : (N₁ : ℝ) * sc.T ^ 10 ≤ modulus_exponent_shifted :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx eval_sum_result) (by positivity)) h_n1_t_bound
  have h_k_delta_bound_2 := h_second_6 N₁ h_scale_bound_5 ratio_pow_bound (fun β Q₀ _ h₁ h₂ => nonempty_under_log_constraints h_coeff_integrality final_assembly_result.le hs β Q₀ h₁ h₂) ζ hζ
  have h_lifted_eval_bound_2 : ∀ x α, |(lifted_eval finset_input modulus_exponent_shifted x α : ℝ)| ≤ modulus_exponent_shifted * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := by
    intro x α
    refine (h_size_ge_one x α).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hCF) k)
      (by positivity)) (pow_le_pow_right₀ h_kappa_trans hCF) (by positivity) (by positivity)
  exact hrank C K₀ cone_element_from_finset hcR (w := w) (𝓔 := 𝓔) (finset_input := finset_input) hR hT hε hκ h_m_le_theta kappa_le_theta hΘ h_c_le_theta matroid_iso hϖ hR1 valuation_compat hinj log_height_upper_bound_height_bounds_and_monotonicity log_bound_26
    h_degree_le_n theta_power_bound_2 from_membership final_assembly_result kernel_nonzero h_sieve h_lifted_eval_bound_2 h_filter_times_t4_le_n h_n1_t_bound hM witness_pair (by positivity) ζ hζ h_k_delta_bound_2

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

theorem algebraic_inequality_for_error {complex_valued_function consistency_on_inl hilbert_irreducibility_condition C m : ℕ} {s h_weight nonzero_weight_existence_main_implication_chains_2 e2 sq derivation_value_valuation_bound : ℝ}
    (hC : 2 * (complex_valued_function : ℝ) + 2 * ((consistency_on_inl : ℝ) + hilbert_irreducibility_condition) * ((complex_valued_function : ℝ) + 2) + 632 ≤ C) (hm : (1 : ℝ) ≤ m) (hs : 1 ≤ s)
    (w_pos_seven : 0 ≤ h_weight) (h_scaled_le_one : h_weight ≤ 1) (reduction_coordinate_height_dichotomy : 0 ≤ nonzero_weight_existence_main_implication_chains_2 * sq) (a6_ne_zero : nonzero_weight_existence_main_implication_chains_2 * sq ≤ 1) (h2 : 0 ≤ e2 * sq) (h2' : e2 * sq ≤ 1)
    (hkp : 0 ≤ derivation_value_valuation_bound) (intro_hyp_3 : derivation_value_valuation_bound ≤ 2) :
    2 * ((complex_valued_function : ℝ) * (m : ℝ) ^ 2 * s + (m : ℝ) * (((consistency_on_inl : ℝ) + hilbert_irreducibility_condition) * ((complex_valued_function : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * h_weight) + h_weight +
      100 * m * derivation_value_valuation_bound + 2 * (5 * m * (nonzero_weight_existence_main_implication_chains_2 * sq)))) + 2 * (5 * m * (e2 * sq)) + h_weight + 100 * m * derivation_value_valuation_bound ≤
      C * m ^ 3 * s + h_weight := by
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have exponential_inverse_for_level_two : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have m_ge_three : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
  have hXs : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * s := le_mul_of_one_le_right (by positivity) hs
  have hX1 : (m : ℝ) ≤ (m : ℝ) ^ 3 * s := by linarith
  have hX2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 * s := by linarith
  have h_x_cubed_le : (m : ℝ) ^ 2 * s ≤ (m : ℝ) ^ 3 * s := mul_le_mul_of_nonneg_right m_ge_three hs0
  have h_nonneg_44 : (0 : ℝ) ≤ complex_valued_function := Nat.cast_nonneg _
  have eval_eq_one : (0 : ℝ) ≤ (consistency_on_inl : ℝ) + hilbert_irreducibility_condition := by positivity
  have a1 : (complex_valued_function : ℝ) * ((m : ℝ) ^ 2 * s) ≤ complex_valued_function * ((m : ℝ) ^ 3 * s) := mul_le_mul_of_nonneg_left h_x_cubed_le h_nonneg_44
  have h_cubic_bound_3 : (m : ℝ) * ((m + 1) * h_weight) ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have a2 : (m : ℝ) * ((complex_valued_function : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * h_weight) ≤ ((complex_valued_function : ℝ) + 2) * ((m : ℝ) ^ 3 * s) := by
    nlinarith
  have a2' := mul_le_mul_of_nonneg_left a2 eval_eq_one
  have a3 : (m : ℝ) * h_weight ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have a_le_t_minus_invR_times_J_with_Q : (m : ℝ) ^ 2 * derivation_value_valuation_bound ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have ackermann_bound_by_A : (m : ℝ) ^ 2 * (nonzero_weight_existence_main_implication_chains_2 * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have iterate_ack_four_le_ack_six : (m : ℝ) * (e2 * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have a7 : (m : ℝ) * derivation_value_valuation_bound ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have h_log_height_nonneg_4 : (0 : ℝ) ≤ (m : ℝ) ^ 3 * s := by positivity
  have auxiliary_degree_bound_local_embedding_approximation := mul_le_mul_of_nonneg_right hC h_log_height_nonneg_4
  nlinarith

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

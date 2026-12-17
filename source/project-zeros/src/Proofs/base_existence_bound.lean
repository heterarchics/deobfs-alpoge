module

public import Proofs.lattice_encoding_bounds
public import Proofs.filtered_coefficients
public import Proofs.sieve_weighted_indicator
public import Proofs.carry_truncation_partition
public import Proofs.sieve_equidistribution_estimate
public import Proofs.bijective_action_lattice_bound
public import Proofs.filter_construction_orthogonality
public import Proofs.injective_map_existence_bound
public import Proofs.complexity_bound_existence
public import Proofs.lower_bound_moment
public import Proofs.sieve_moment_inequality

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.weighted_indicator_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.Filter spectral_character_approximation.pairing_pattern_structure spectral_character_approximation.sieve_construction_estimates

theorem base_existence_bound (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ algebraic_height_bounds_3 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    ∀ hS : lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, additive_combinatorics_sieve.weighted_integral_sum_additive_combinatorics_sieve sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.field_sieve_data sc q (a φ),
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), bounded_injective_encoding algebraic_height_bounds_3 𝓔 N →
      (N : ℝ) * (algebraic_height_bounds_3 : ℝ) ^ m * ((κ : ℝ) * m) ^ algebraic_height_bounds_3 * sc.T ^ 4 ≤ 2 ^ e →
      Le (shift_encoding_mod_q 𝓔 N (2 ^ e)) (scaled_combination_filter (base_height_threshold h) (κ * ⌈(base_height_threshold h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          sieve_equidistribution.indicator_map (fun _ : is_norm_on_R2 κ m => 2 ^ e) v 0 (sieve_equidistribution.scaled_zmod_module (Q := fun _ : is_norm_on_R2 κ m => q) 0 fun α => J₀ α.1))
        (filter_construction_sieve_constructions_2 (w := w) 𝓔 N (base_height_threshold h) R) (zmod_equidistribution_main.sieve_decay_power sc 6) := by
  obtain ⟨h_submodule_result, hA⟩ := main_existence_and_moment_bounds.main_lemma_large hH
  obtain ⟨h_bound_105, hB⟩ := main_existence_and_moment_bounds.main_complexity_bound_main_existence_and_moment_bounds hH
  obtain ⟨h_lower_bound_17, hF⟩ := main_existence_and_moment_bounds.main_lower_bound_existence_main_existence_and_moment_bounds hH
  refine ⟨max h_submodule_result (max h_bound_105 h_lower_bound_17), fun ce hce algebraic_height_bounds_3 => ?_⟩
  obtain ⟨CA, hA⟩ := hA ce (le_trans (le_max_left _ _) hce) algebraic_height_bounds_3
  obtain ⟨box_combined_bound, hB⟩ := hB ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce) algebraic_height_bounds_3
  obtain ⟨complex_valued_function, hF⟩ := hF ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce) algebraic_height_bounds_3
  refine ⟨max CA (max box_combined_bound complex_valued_function), fun C hC => ?_⟩
  obtain ⟨combined_param, hA⟩ := hA C (le_trans (le_max_left _ _) hC)
  obtain ⟨tower_height_base, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨cF, hF⟩ := hF C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine ⟨max 2 (max combined_param (max tower_height_base cF)), ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS e q _ he coroot_commutes_with_other_e hq hq' a ha J₀ 𝓔 hE hN
  have hermitian_matrix_eq : combined_param ≤ max 2 (max combined_param (max tower_height_base cF)) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_nonvanishing_5 : tower_height_base ≤ max 2 (max combined_param (max tower_height_base cF)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hcF : cF ≤ max 2 (max combined_param (max tower_height_base cF)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have norm_inv_two_complex_le_one : 2 ≤ max 2 (max combined_param (max tower_height_base cF)) := le_max_left _ _
  have extended_node_to_base := fun v boolean_component_weight => hA _ hermitian_matrix_eq B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS e q he coroot_commutes_with_other_e hq hq' a ha J₀ 𝓔 hE hN v boolean_component_weight
  have h_p_divides := fun v boolean_component_weight => hB _ h_nonvanishing_5 B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS e q he coroot_commutes_with_other_e hq hq' a ha J₀ 𝓔 hE hN v boolean_component_weight
  have h_component := fun v boolean_component_weight => hF _ hcF B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS e q he coroot_commutes_with_other_e hq hq' a ha J₀ 𝓔 hE hN v boolean_component_weight
  have prime_avoid_divisibility : ∀ i : Fin 3, example_values i = some (-1) ∨ example_values i = some (-2) ∨ example_values i = none := by
    intro i
    fin_cases i <;> simp [example_values]
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := hS.hh
  have hϖ : 0 < base_height_threshold h := Real.toNNReal_pos.mpr (by positivity)
  have existence_special_eigenvector : good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T :=
    le_trans (by calc (100 : ℝ) = 10 ^ 2 := by norm_num
                    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_sc_lower_bound
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := le_trans zero_le_one analytic_approx
  have height_product_bound : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ analytic_approx norm_inv_two_complex_le_one) hS.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have hbase : ((base_height_threshold h : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have h_sc_bound_2 : sc.T ≤ ((base_height_threshold h : ℝ≥0) : ℝ) := by
    rw [hbase]
    nlinarith [mul_le_mul_of_nonneg_left h_sc_lower_bound valuation_subring_integral]
  have hnum := main_existence_and_moment_bounds.bound_on_sixth_moment sc hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle _ h_sc_bound_2
  unfold filter_construction_sieve_constructions_2 scaled_combination_filter
  refine spectral_character_approximation.matrix_word_data.le_monotone_in_delta (spectral_character_approximation.matrix_word_data.smul_le_mono (spectral_character_approximation.matrix_word_data.lattice_distance_bound_predicate_height_bounds fin3_embedding_injective existence_special_eigenvector (by norm_num) hϖ
    (fun i => extended_node_to_base (example_values i) (prime_avoid_divisibility i)) (fun i => h_p_divides (example_values i) (prime_avoid_divisibility i))
    (fun i => h_component (example_values i) (prime_avoid_divisibility i))) 3) ?_
  push_cast
  linarith

end spectral_character_approximation.Base.weighted_indicator_approximation

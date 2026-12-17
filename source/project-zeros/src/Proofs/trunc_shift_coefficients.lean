module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.bijective_pairing_hypotheses
public import Proofs.pigeonhole_mod_lift
public import Proofs.admissible_function_sieve
public import Proofs.polytope_approximation_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.monotone_map_inequalities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem trunc_preserves_property_polytope_transform_property_preservation {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (θ : ℝ≥0) : (cap_at_threshold P θ).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨hanti, hle, house_zero_eq_zero_house_function_and_theta_polynomials, hsupp⟩ := hP
  refine ⟨fun k i j hij => min_le_min_right _ (hanti k hij), fun j k => (min_le_left _ _).trans (hle j k),
    fun j k hj => by simp [cap_at_threshold, house_zero_eq_zero_house_function_and_theta_polynomials j k hj], fun j k kernel_nonzero_2 => hsupp j k ?_⟩
  intro h0
  apply kernel_nonzero_2
  simp [cap_at_threshold, h0]

theorem shift_preserves_property_polytope_transform_property_preservation {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (θ : ℝ≥0) : (subtract_threshold_sieve_construction_estimates P θ).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  obtain ⟨hanti, hle, house_zero_eq_zero_house_function_and_theta_polynomials, hsupp⟩ := hP
  refine ⟨fun k i j hij => tsub_le_tsub_right (hanti k hij) _, fun j k => tsub_le_self.trans (hle j k),
    fun j k hj => by simp [subtract_threshold_sieve_construction_estimates, house_zero_eq_zero_house_function_and_theta_polynomials j k hj], fun j k kernel_nonzero_2 => hsupp j k ?_⟩
  intro h0
  apply kernel_nonzero_2
  simp [subtract_threshold_sieve_construction_estimates, h0]

theorem min_truncation_eval (P : grid_function_type) (θ : ℝ≥0) (h η : ℝ) :
    (cap_at_threshold P θ).iterative_join h η = fun j μ => min (P.iterative_join h η j μ) θ := by
  funext j μ
  unfold grid_function_type.iterative_join cap_at_threshold
  split_ifs <;> simp

theorem subtraction_shift_eval (P : grid_function_type) (θ : ℝ≥0) (h η : ℝ) :
    (subtract_threshold_sieve_construction_estimates P θ).iterative_join h η = fun j μ => P.iterative_join h η j μ - θ := by
  funext j μ
  unfold grid_function_type.iterative_join subtract_threshold_sieve_construction_estimates
  split_ifs <;> simp

end spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.monotone_map_inequalities

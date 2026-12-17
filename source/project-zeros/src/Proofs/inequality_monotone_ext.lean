module
public import Proofs.weight_profile_sieve
public import Proofs.frequency_window_major_arc
public import Proofs.valuation_ordering_property
public import Proofs.predicate_height_bounds
public import Proofs.free_lattice_independence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem inequality_system_monotone_extension {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ em : ℝ}
    (I : weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ em) {D' R' o' ν' U' δ' delta_prime Λ' em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ delta_prime)
    (hΛ : Λ ≤ Λ') (he : em ≤ em') :
    ∃ I' : weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D' R' o' ν' lo U' δ' delta_prime S Λ' em', I'.y = I.y := by
  refine
    ⟨{ h_weight_ineq := I.h_weight_ineq
       weight_bound := I.weight_bound
       support_outside_range := I.support_outside_range
       weight_eq_log_growth := I.weight_eq_log_growth
       y := I.y
       rat := matrix_word_data.predicate_monotone_upper_predicate_height_bounds I.rat hR hD ho
       ball_bounds := I.ball_bounds.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => matrix_word_data.le_monotone_in_delta (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := matrix_word_data.monotone_predicate_height_bounds_3 I.mod hΛ he
       q1_t_pow_le_q := I.q1_t_pow_le_q }, rfl⟩
  intro Q _ hQ nonvanishing_log_representation J
  exact matrix_word_data.le_monotone_in_delta (I.abv Q hQ (fun α => ⟨(nonvanishing_log_representation α).1, (nonvanishing_log_representation α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework

module

public import Proofs.shear_matrix_equidistribution
public import Proofs.rational_point_evaluation

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.good_point_evaluation_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem y_independent_of_point_choice {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt nonvanishing_specialization_derivation_wronskian_galois_invarian : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) (h_witt_cond : good_point_condition_predicate_height_bounds ν nonvanishing_specialization_derivation_wronskian_galois_invarian) (t : ℝ≥0) (R : ℕ) (z : Fin k → approximation_data_field_sieve_construction w Γ)
    (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    norm_from_origin ((to_multilinear_map hν pt t R z).Y X) = norm_from_origin ((to_multilinear_map hν nonvanishing_specialization_derivation_wronskian_galois_invarian t R z).Y X) := by
  change norm_from_origin (scaled_equidistributed_point hν pt t R z X) = norm_from_origin (scaled_equidistributed_point hν nonvanishing_specialization_derivation_wronskian_galois_invarian t R z X)
  simp only [scaled_equidistributed_point]
  rw [norm_smul_nnreal, norm_smul_nnreal, evaluation_equality_for_valid_points hν existence_special_eigenvector h_witt_cond t R z X]

end spectral_character_approximation.canonical_submodule_pair.good_point_evaluation_properties

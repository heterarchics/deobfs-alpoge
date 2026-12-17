module

public import Proofs.approximation_map_existence_3
public import Proofs.inner_product_quadratic_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_evaluation_vanishing
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem independent_evaluation_vanishes (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, decreasing_truncated_sequence_prop n (A i)) {E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable fun o i => E i o) {Γ : Type}
    {Z : product_finite_type → Γ} (h_indep_29 : Indep (fun o i => E i o) Z) :
    inner_product_form (kernel_quotient_path_construction (w.A.res P) Z) (w.omega_is_good.cone_module_from_family P n A E) = 0 := by
  have g_lt_encard : w.omega_is_good.cone_module_from_family P n A E =
      (w.omega_is_good.core P).core_morphism_map (additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P hP) n A fun o i => E i o) := by
    unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family additive_combinatorics_sieve.Cone.cone_module_from_family
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos hP]
    exact (entropy_decomposition_determinant.probabilistic_independence_bounds.embedding_homomorphism_construction.flat_rep_sum_commutes _ _ _ _).symm
  rw [g_lt_encard]
  show inner_product_form (kernel_quotient_path_construction (w.omega_is_good.A.res P) Z) _ = 0
  rw [← (w.omega_is_good.core P).localized_construction h_indep_29.2.1, ((w.omega_is_good.core P).embedding_preserves_gram_and_norm _ _).1, inner_symm_normed_cone_structure]
  have h_transform_valid := additive_combinatorics_sieve.Cone.transform_preserves_validity (w.omega_is_good.sys P hP) hA
  exact inner_indep_families_zero h_indep_29 (h_transform_valid.apply_satisfies _ hE) (additive_combinatorics_sieve.Cone.transform_output_property (w.omega_is_good.sys P hP) hA hE) (W_Z_satisfies_predicate h_indep_29.2.1)

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.independent_evaluation_vanishing

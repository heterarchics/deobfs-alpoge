module
public import Proofs.approximation_map_existence_3
public import Proofs.convex_sum_pairing_bounds
public import Proofs.pairwise_independence_sum
public import Proofs.cone_construction_properties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.sum_additivity_over_embeddings_2
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L}

open Classical in
theorem sum_additivity_over_embeddings (P : Nat.Primes) {n : ℕ} {a a' : bounded_measurable_function L} (ha : ∀ τ, decreasing_truncated_sequence_prop n (a τ))
    (ha' : ∀ τ, decreasing_truncated_sequence_prop n (a' τ)) (E : Unit × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n))
    (hE : uniform_random_variable fun o i => E i o) :
    (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P n ((a + a') p.2) (E p)) =
      (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P n (a p.2) (E p)) ⊞₂
        (span_of_finset_pairwise Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.omega_is_good.parallel_set P n (a' p.2) (E p)) := by
  have hu : ∀ p, uniform_random_variable (E p) := ((indep_pi_iff (E := E)).1 hE).1
  simp only [Pi.add_apply]
  unfold additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.omega_is_good.sys P h7).existence_orthogonal_cone_family (n := n) (E := E) hE
    have hx : ∀ p : Unit × (L ≃ₐ[ℚ] L), mollifier_function_construction (w.omega_is_good.sys P h7) n (a p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone _ (ha p.2))
    have hx' : ∀ p : Unit × (L ≃ₐ[ℚ] L), mollifier_function_construction (w.omega_is_good.sys P h7) n (a' p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone _ (ha' p.2))
    have bound_add_diophantine_approximation_bounds_7 : ∀ p : Unit × (L ≃ₐ[ℚ] L), mollifier_function_construction (w.omega_is_good.sys P h7) n (a p.2 + a' p.2) (E p) =
        mollifier_function_construction (w.omega_is_good.sys P h7) n (a p.2) (E p) ⊞₂ mollifier_function_construction (w.omega_is_good.sys P h7) n (a' p.2) (E p) :=
      fun p => additive_combinatorics_sieve.Cone.cone_construction_additive _ (ha p.2) (ha' p.2) (hu p)
    have e1 := additive_combinatorics_sieve.Core.core_linear_map (w.omega_is_good.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => mollifier_function_construction (w.omega_is_good.sys P h7) n (a p.2 + a' p.2) (E p)
    have e2 := additive_combinatorics_sieve.Core.core_linear_map (w.omega_is_good.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => mollifier_function_construction (w.omega_is_good.sys P h7) n (a p.2) (E p)
    have eval_rename_sum_inr_eq_aeval_map := additive_combinatorics_sieve.Core.core_linear_map (w.omega_is_good.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => mollifier_function_construction (w.omega_is_good.sys P h7) n (a' p.2) (E p)
    rw [← e1, ← e2, ← eval_rename_sum_inr_eq_aeval_map, ← (w.omega_is_good.core P).additive_probabilistic_independence_bounds, additive_combinatorics_sieve.pointwise_add_distrib hfl _ hx hx']
    simp only [bound_add_diophantine_approximation_bounds_7]
  · simp only [dif_neg h7, additive_combinatorics_sieve.sum_of_zero_is_zero_additive_combinatorics_sieve, normed_smul_metric_space.op_zero_right]

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.sum_additivity_over_embeddings_2

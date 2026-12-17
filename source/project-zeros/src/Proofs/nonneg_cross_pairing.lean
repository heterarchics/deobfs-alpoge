module

public import Proofs.approximation_map_existence_3
import Proofs.cone_construction_properties
import Proofs.sieve_cone_bound
import Proofs.independent_family_props
import Proofs.probabilistic_independence_core
import Proofs.convex_cone_partial_sums
import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.triangle_inequality_distance_bounds.cross_pairing_nonnegativity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nonneg_cross_pairing (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) {ν ν' : Type} [Fintype ν] [Fintype ν']
    {n n' : ℕ} {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {A' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, decreasing_truncated_sequence_prop n (A i)) (hA' : ∀ i, decreasing_truncated_sequence_prop n' (A' i))
    {E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)} {E' : ν' × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n')}
    {V : ν → product_finite_type → 𝓞 L} {V' : ν' → product_finite_type → 𝓞 L} {ε ε' : ℝ} (hE : w.evasion_condition_field_sieve_construction_2 P n ε E V) (h_k_exists_2 : w.evasion_condition_field_sieve_construction_2 P n' ε' E' V') :
    0 ≤ inner_product_form (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P n (A i) (E i))
      (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P n' (A' i) (E' i)) := by
  classical
  have h_e_eq_zero : uniform_random_variable fun o i => E i o := hE.1
  have h_split_degree_zero : uniform_random_variable fun o i => E' i o := h_k_exists_2.1
  have h_eisenstein_data : ∀ i, uniform_random_variable (E i) := (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff.mp h_e_eq_zero).1
  have h_embedding_exists : ∀ j, uniform_random_variable (E' j) := (entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pi_iff.mp h_split_degree_zero).1
  have single : ∀ i j, 0 ≤ inner_product_form (w.omega_is_good.parallel_set P n (A i) (E i)) (w.omega_is_good.parallel_set P n' (A' j) (E' j)) := by
    intro i j
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set]
    split_ifs with h
    · rw [((w.omega_is_good.core P).embedding_preserves_gram_and_norm _ _).1]
      exact additive_combinatorics_sieve.Cone.S_P_pos _ (hA i) (h_eisenstein_data i)
        ((additive_combinatorics_sieve.Cone.cone_matrix_frobenius_sieve.sieve_value_is_bounded _ (hA' j) (h_embedding_exists j)).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer (h_embedding_exists j).1)
    · simp
  set u := fun i => w.omega_is_good.parallel_set P n (A i) (E i)
  set v := fun j => w.omega_is_good.parallel_set P n' (A' j) (E' j)
  calc (0 : ℝ) ≤ ∑ i, ∑ j, inner_product_form (u i) (v j) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => single i j
    _ ≤ ∑ i, inner_product_form (u i) (span_of_finset_pairwise Finset.univ v) := Finset.sum_le_sum fun i _ => pairing_finset_sum _ _ _
    _ = ∑ i, inner_product_form (span_of_finset_pairwise Finset.univ v) (u i) := Finset.sum_congr rfl fun i _ => inner_symm_normed_cone_structure _ _
    _ ≤ inner_product_form (span_of_finset_pairwise Finset.univ v) (span_of_finset_pairwise Finset.univ u) := pairing_finset_sum _ _ _
    _ = inner_product_form (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ v) := inner_symm_normed_cone_structure _ _

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.triangle_inequality_distance_bounds.cross_pairing_nonnegativity

module

public import Proofs.sieve_predicate_ops
public import Proofs.finite_sum_convex_fubini
public import Proofs.pairwise_independence_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem pi_congr_equiv_invariance {Γ : σ → Type} [∀ α, Fintype (Γ α)] (d : σ' ≃ σ) (F : ∀ α, approximation_data_field_sieve_construction w (Γ α))
    (Z : product_finite_type → ∀ α, Γ α) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    (approximation_data_field_sieve_construction.iInf_mem_x F).Y Z = (approximation_data_field_sieve_construction.iInf_mem_x fun a => F (d a)).Y fun o a => Z o (d a) := by
  obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun α o => Z o α)).mp one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family hI (x := fun α => (F α).Y fun o => Z o α)
    fun α => ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((F α).mean _ (hU α)), (F α).fix _ (hU α)⟩
  show span_of_finset_pairwise Finset.univ (fun α => (F α).Y fun o => Z o α) =
    span_of_finset_pairwise Finset.univ fun a => (F (d a)).Y fun o => Z o (d a)
  have h := injective_reindex_sum hK (fun α => (F α).Y fun o => Z o α) hmem d Finset.univ
    fun i _ j _ hij => d.injective hij
  rw [Finset.image_univ_of_surjective d.surjective] at h
  exact h.symm

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression

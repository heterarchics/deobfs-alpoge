module
public import Proofs.diophantine_approximation_stability
public import Proofs.convex_cone_partial_sums
public import Proofs.convex_finsum_properties
public import Proofs.normed_cone_structure
public import Proofs.finite_sum_convex_fubini

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.option_independence
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {K : Set X}

theorem option_univ_decomposition (h : convex_hull_like_set K) {α : Type} [Fintype α] (u : Option α → X) (hu : ∀ i, u i ∈ K) :
    span_of_finset_pairwise Finset.univ u = u none ⊞₂ span_of_finset_pairwise Finset.univ fun a => u (some a) := by
  classical
  have hU : (Finset.univ : Finset (Option α)) = insert none (Finset.univ.map Function.Embedding.some) := by
    ext i; cases i <;> simp
  have hn : none ∉ (Finset.univ : Finset α).map Function.Embedding.some := by simp
  rw [hU, independent_sum_insert h hn (fun i _ => hu i),
    convex_finset_sum_and_digit_independence.sum_embedding_map h Function.Embedding.some (fun i _ => hu _)]
  rfl

theorem double_option_univ_decomposition (h : convex_hull_like_set K) {ι : Type} [Fintype ι] (u : Option (Option ι) → X)
    (hu : ∀ i, u i ∈ K) :
    span_of_finset_pairwise Finset.univ u = u none ⊞₂ u (some none) ⊞₂ span_of_finset_pairwise Finset.univ fun z => u (some (some z)) := by
  rw [option_univ_decomposition h u hu, option_univ_decomposition h (fun a => u (some a)) (fun a => hu _),
    convex_hull_like_set.associativity_x h (hu _) (hu _) (additive_combinatorics_sieve.cone_sum_in_cone h _ fun i _ => hu _)]

end spectral_character_approximation.main_structure_spectral_character_approximation.option_independence

end

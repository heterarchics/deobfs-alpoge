module
public import Proofs.cone_box_approximation
public import Proofs.modular_assignment_setup
public import Proofs.perm_homomorphism_commutes
public import Proofs.convex_finsum_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

section Flat
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {𝒦 : Set X}

theorem binary_op_associativity_additive_combinatorics_sieve (h : convex_hull_like_set 𝒦) {x y z : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) :
    x ⊞₂ (y ⊞₂ z) = (x ⊞₂ y) ⊞₂ z := by
  have h1 := convex_finset_sum_and_digit_independence.shift_rearrangement h hy hz hx h.zero
  rw [op_zero_right, op_zero_right] at h1
  rw [op_commutativity x (y ⊞₂ z), h1, op_commutativity y x]

theorem finite_sum_mem_set (h : convex_hull_like_set 𝒦) {ι : Type} (s : Finset ι) {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) :
    span_of_finset_pairwise s u ∈ 𝒦 := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => exact h.zero
  | cons b l ih => exact h.box _ (hu b) _ ih

theorem finite_sum_disjoint_union_additive_combinatorics_sieve_2 (h : convex_hull_like_set 𝒦) {ι : Type} [DecidableEq ι] {s t : Finset ι} (hst : Disjoint s t)
    {u : ι → X} (hu : ∀ i, u i ∈ 𝒦) : span_of_finset_pairwise (s ∪ t) u = span_of_finset_pairwise s u ⊞₂ span_of_finset_pairwise t u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hat : a ∉ s ∪ t := by
      simp only [Finset.mem_union, not_or]
      exact ⟨ha, Finset.disjoint_left.1 hst (Finset.mem_insert_self a s)⟩
    rw [Finset.insert_union, weighted_avg_insert_decompose h hat (fun i _ => hu i), weighted_avg_insert_decompose h ha (fun i _ => hu i),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a s) hst)]
    exact binary_op_associativity_additive_combinatorics_sieve h (hu a) (finite_sum_mem_set h s hu) (finite_sum_mem_set h t hu)

theorem finite_sum_sum_type_decompose (h : convex_hull_like_set 𝒦) {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] {u : σ ⊕ τ → X} (hu : ∀ i, u i ∈ 𝒦) :
    span_of_finset_pairwise Finset.univ u = span_of_finset_pairwise Finset.univ (fun α => u (Sum.inl α)) ⊞₂ span_of_finset_pairwise Finset.univ (fun β => u (Sum.inr β)) := by
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have hd : Disjoint (Finset.univ.map (Function.Embedding.inl : σ ↪ σ ⊕ τ))
      (Finset.univ.map (Function.Embedding.inr : τ ↪ σ ⊕ τ)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hx'
    cases hb
  rw [huniv, finite_sum_disjoint_union_additive_combinatorics_sieve_2 h hd hu, convex_finset_sum_and_digit_independence.sum_embedding_map h _ (fun i _ => hu _),
    convex_finset_sum_and_digit_independence.sum_embedding_map h _ (fun i _ => hu _)]
  rfl

end Flat

end additive_combinatorics_sieve

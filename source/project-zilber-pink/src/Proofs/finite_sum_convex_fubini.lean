module

public import Proofs.convex_cone_partial_sums

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {K : Set X}

theorem cone_sum_in_cone (h : convex_hull_like_set K) {σ : Type} (s : Finset σ) {u : σ → X} (hu : ∀ i ∈ s, u i ∈ K) :
    span_of_finset_pairwise s u ∈ K := by
  have hl : ∀ l : List X, (∀ x ∈ l, x ∈ K) → l.foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons a l ih =>
      intro implies_hecke_eigenvec_and_sl2_triple_3
      exact h.box _ (implies_hecke_eigenvec_and_sl2_triple_3 a (List.mem_cons_self ..)) _ (ih fun x hx => implies_hecke_eigenvec_and_sl2_triple_3 x (List.mem_cons_of_mem _ hx))
  unfold span_of_finset_pairwise
  apply hl
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact hu i (Finset.mem_toList.mp hi)

theorem finite_sum_empty_eq_zero {σ : Type} (u : σ → X) : span_of_finset_pairwise (∅ : Finset σ) u = 0 := by
  unfold span_of_finset_pairwise
  simp

theorem finite_sum_disjoint_union_additive_combinatorics_sieve_3 (h : convex_hull_like_set K) {σ : Type} [DecidableEq σ] {s s' : Finset σ} (hd : Disjoint s s')
    {u : σ → X} (hu : ∀ i ∈ s ∪ s', u i ∈ K) : span_of_finset_pairwise (s ∪ s') u = span_of_finset_pairwise s u ⊞₂ span_of_finset_pairwise s' u := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.empty_union, finite_sum_empty_eq_zero, midpoint_zero_left]
  | @insert a s ha ih =>
    have hd' : Disjoint s s' := Finset.disjoint_of_subset_left (Finset.subset_insert a s) hd
    have has_deriv_at_from_fderiv_nonvanishing_interpolation : a ∉ s' := Finset.disjoint_left.mp hd (Finset.mem_insert_self a s)
    have hu' : ∀ i ∈ s ∪ s', u i ∈ K := fun i hi => hu i (by
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hi)
      · exact Finset.mem_union_right _ hi)
    have hna : a ∉ s ∪ s' := by
      intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact ha hm
      · exact has_deriv_at_from_fderiv_nonvanishing_interpolation hm
    rw [Finset.insert_union, weighted_avg_insert_decompose h hna (fun i hi => hu i (by rw [Finset.insert_union]; exact hi)),
      ih hd' hu', weighted_avg_insert_decompose h ha (fun i hi => hu i (Finset.mem_union_left _ hi))]
    have hua : u a ∈ K := hu a (Finset.mem_union_left _ (Finset.mem_insert_self a s))
    have hs : span_of_finset_pairwise s u ∈ K := cone_sum_in_cone h s fun i hi => hu' i (Finset.mem_union_left _ hi)
    have hs' : span_of_finset_pairwise s' u ∈ K := cone_sum_in_cone h s' fun i hi => hu' i (Finset.mem_union_right _ hi)
    exact (h.shift_associativity hua hs hs').symm

theorem finite_sum_embedding_map (h : convex_hull_like_set K) {σ τ : Type} [DecidableEq σ] [DecidableEq τ] (e : σ ↪ τ) (s : Finset σ)
    {u : τ → X} (hu : ∀ i ∈ s.map e, u i ∈ K) : span_of_finset_pairwise (s.map e) u = span_of_finset_pairwise s (u ∘ e) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, finite_sum_empty_eq_zero, finite_sum_empty_eq_zero]
  | @insert a s ha ih =>
    have h_remainder_9 : e a ∉ s.map e := by simpa using ha
    rw [Finset.map_insert, weighted_avg_insert_decompose h h_remainder_9 (fun i hi => hu i (by rwa [Finset.map_insert])),
      ih (fun i hi => hu i (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem hi)),
      weighted_avg_insert_decompose h ha (fun i hi => by
        obtain rfl | hi := Finset.mem_insert.mp hi
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_self _ _)
        · exact hu (e i) (by rw [Finset.map_insert]; exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e hi)))]
    rfl

theorem finite_sum_fubini (h : convex_hull_like_set K) {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
    (u : σ × ι → X) (hu : ∀ k, u k ∈ K) :
    span_of_finset_pairwise Finset.univ u = span_of_finset_pairwise Finset.univ fun i => span_of_finset_pairwise Finset.univ fun α => u (α, i) := by
  have key : ∀ t : Finset ι, span_of_finset_pairwise (Finset.univ ×ˢ t) u = span_of_finset_pairwise t fun i => span_of_finset_pairwise Finset.univ fun α => u (α, i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.product_empty, finite_sum_empty_eq_zero, finite_sum_empty_eq_zero]
    | @insert i t hi ih =>
      have hsplit : (Finset.univ : Finset σ) ×ˢ insert i t = (Finset.univ ×ˢ {i}) ∪ (Finset.univ ×ˢ t) := by
        rw [Finset.insert_eq, Finset.product_union]
      have hd : Disjoint ((Finset.univ : Finset σ) ×ˢ {i}) (Finset.univ ×ˢ t) := by
        rw [Finset.disjoint_product]
        right
        exact Finset.disjoint_singleton_left.mpr hi
      rw [hsplit, finite_sum_disjoint_union_additive_combinatorics_sieve_3 h hd (fun k _ => hu k), ih, Finset.product_singleton, finite_sum_embedding_map h _ _ (fun k _ => hu k),
        weighted_avg_insert_decompose h hi (fun j _ => cone_sum_in_cone h _ fun α _ => hu (α, j))]
      rfl
  rw [← key Finset.univ, Finset.univ_product_univ]

end additive_combinatorics_sieve

module

public import Proofs.spectral_approximation_main

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.decays_at_infinity_with_integrable_weight
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {σ X : Type} [DecidableEq σ] [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

def color_indicator (s : Finset σ) (u : σ → X) (A : Finset σ) : X :=
  span_of_finset_pairwise s fun j => if j ∈ A then u j else 0

theorem fold_of_zero_list_is_identity (l : List σ) (v : σ → X) (z : X) (boolean_component_weight : ∀ j ∈ l, v j = 0) :
    (l.map v).foldr (· ⊞₂ ·) z = z := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [boolean_component_weight a List.mem_cons_self, ih fun j hj => boolean_component_weight j (List.mem_cons_of_mem a hj), midpoint_zero_left]

theorem partial_sum_via_fold (s : Finset σ) (u : σ → X) (n : ℕ) :
    color_indicator s u (s.toList.drop n).toFinset = ((s.toList.drop n).map u).foldr (· ⊞₂ ·) 0 := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : List.Disjoint (s.toList.take n) (s.toList.drop n) := List.disjoint_take_drop hnd le_rfl
  unfold color_indicator span_of_finset_pairwise
  conv_lhs => rw [← List.take_append_drop n s.toList]
  rw [List.map_append, List.foldr_append, fold_of_zero_list_is_identity]
  · congr 1
    refine List.map_congr_left fun j hj => ?_
    simp [List.mem_toFinset.2 hj]
  · intro j hj
    have : j ∉ s.toList.drop n := fun h => hdis hj h
    simp [List.mem_toFinset, this]

theorem finset_induction_by_insertion (s : Finset σ) (Q : Finset σ → Prop) (h0 : Q ∅)
    (reduce_polynomial_identity_to_S : ∀ (A : Finset σ) (k : σ), A ⊆ s → k ∈ s → k ∉ A →
      (∀ (Y : Type) [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y] (u : σ → Y),
        color_indicator s u (insert k A) = u k ⊞₂ color_indicator s u A) →
      Q A → Q (insert k A)) : Q s := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have key : ∀ m n : ℕ, n + m = s.toList.length → Q (s.toList.drop n).toFinset := by
    intro m
    induction m with
    | zero =>
      intro n hn
      rw [Nat.add_zero] at hn
      subst hn
      rw [List.drop_length, List.toFinset_nil]
      exact h0
    | succ m ih =>
      intro n hn
      have hlt : n < s.toList.length := by omega
      have hd : s.toList.drop n = s.toList[n] :: s.toList.drop (n + 1) := List.drop_eq_getElem_cons hlt
      have h_not_diff : (s.toList.drop n).Nodup := hnd.sublist (List.drop_sublist _ _)
      rw [hd] at h_not_diff
      have hk : s.toList[n] ∉ (s.toList.drop (n + 1)).toFinset := by
        rw [List.mem_toFinset]; exact (List.nodup_cons.1 h_not_diff).1
      have hsub : (s.toList.drop (n + 1)).toFinset ⊆ s := by
        intro j hj
        rw [List.mem_toFinset] at hj
        exact Finset.mem_toList.1 (List.mem_of_mem_drop hj)
      have homomorphism_lift_via_surjection : s.toList[n] ∈ s := Finset.mem_toList.1 (List.getElem_mem hlt)
      have h_algebraic_indep : (s.toList.drop n).toFinset = insert s.toList[n] (s.toList.drop (n + 1)).toFinset := by
        rw [hd, List.toFinset_cons]
      rw [h_algebraic_indep]
      refine reduce_polynomial_identity_to_S _ _ hsub homomorphism_lift_via_surjection hk (fun Y _ _ _ u => ?_) (ih (n + 1) (by omega))
      rw [← h_algebraic_indep, partial_sum_via_fold, partial_sum_via_fold, hd, List.map_cons, List.foldr_cons]
  have := key s.toList.length 0 (by omega)
  simpa using this

theorem partial_sum_empty_is_zero (s : Finset σ) (u : σ → X) : color_indicator s u ∅ = 0 := by
  unfold color_indicator span_of_finset_pairwise
  exact fold_of_zero_list_is_identity _ _ _ fun j _ => by simp

theorem partial_sum_full_set_equals_sum (s : Finset σ) (u : σ → X) : color_indicator s u s = span_of_finset_pairwise s u := by
  unfold color_indicator
  exact finset_sum_congr_modular_pair_constructions fun i hi => by simp [hi]

theorem finset_sum_le_fold (s : Finset σ) (u : σ → X) (z : X) : ∑ j ∈ s, inner_product_form z (u j) ≤ inner_product_form z (span_of_finset_pairwise s u) := by
  rw [← partial_sum_full_set_equals_sum s u]
  refine finset_induction_by_insertion s (fun A => ∑ j ∈ A, inner_product_form z (u j) ≤ inner_product_form z (color_indicator s u A)) ?_ ?_
  · simp [partial_sum_empty_is_zero]
  · intro A k _ _ h_mul_le_mul_21 fiber_product_construction hQ
    show ∑ j ∈ insert k A, inner_product_form z (u j) ≤ inner_product_form z (color_indicator s u (insert k A))
    rw [Finset.sum_insert h_mul_le_mul_21, fiber_product_construction X u]
    linarith [additive_pairing z (u k) (color_indicator s u A)]

theorem product_metric_triangle (s : Finset σ) (u v : σ → X) :
    dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ j ∈ s, dist (u j) (v j) := by
  rw [← partial_sum_full_set_equals_sum s u, ← partial_sum_full_set_equals_sum s v]
  refine finset_induction_by_insertion s (fun A => dist (color_indicator s u A) (color_indicator s v A) ≤ ∑ j ∈ A, dist (u j) (v j)) ?_ ?_
  · simp [partial_sum_empty_is_zero]
  · intro A k _ _ h_mul_le_mul_21 fiber_product_construction hQ
    show dist (color_indicator s u (insert k A)) (color_indicator s v (insert k A)) ≤ ∑ j ∈ insert k A, dist (u j) (v j)
    rw [Finset.sum_insert h_mul_le_mul_21, fiber_product_construction X u, fiber_product_construction X v]
    linarith [op_lipschitz (u k) (color_indicator s u A) (v k) (color_indicator s v A)]

end spectral_character_approximation.main_structure_spectral_character_approximation.decays_at_infinity_with_integrable_weight

end

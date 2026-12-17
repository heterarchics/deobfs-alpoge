module

public import Proofs.asymptotic_relation_properties
public import Proofs.finset_sum_cone_lemmas

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
  | gen {x y} : S x y → Span S x y
  | zero : Span S 0 0
  | smul (c : ℝ≥0) {x y} : Span S x y → Span S (c • x) (c • y)
  | box {x y x' y'} : Span S x y → Span S x' y' → Span S (x ⊞₂ x') (y ⊞₂ y')

structure span_structure (Ξ h_dense_subspace : M.F) (ℬ : Set M.F) (S : M.F → M.F → Prop) : Prop where
  top_relation : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace
  flat : convex_hull_like_set ℬ
  transitive_via : ∀ y ∈ ℬ, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate Ξ h_dense_subspace y
  mem : ∀ x y, S x y → y ∈ ℬ
  Z_satisfies_relation : ∀ x y, S x y → corner_distance_structure Ξ x y
  ge : ∀ x y x' y', S x y → S x' y' → inner_product_form y y' ≤ inner_product_form x x'

variable {Ξ h_dense_subspace : M.F} {ℬ : Set M.F} {S : M.F → M.F → Prop} {x y x' y' : M.F}

theorem Span.span_of_finset_pairwise {σ : Type} {s : Finset σ} {u v : σ → M.F} (h : ∀ i ∈ s, Span S (u i) (v i)) :
    Span S (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) := by
  replace h : ∀ i ∈ s.toList, Span S (u i) (v i) := fun i hi => h i (Finset.mem_toList.1 hi)
  unfold probabilistic_independence_bounds.span_of_finset_pairwise
  revert h
  induction s.toList with
  | nil => exact fun _ => .zero
  | cons a l ih => exact fun h => .box (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
theorem Span.span_member_in_closed_set {𝒦 : Set M.F} (cone_indep_bounds : convex_cone_with_addition 𝒦) (hS : ∀ x y, S x y → x ∈ 𝒦) (h : Span S x y) :
    x ∈ 𝒦 := by
  induction h with
  | gen hs => exact hS _ _ hs
  | zero => exact cone_indep_bounds.zero
  | smul c _ ih => exact cone_indep_bounds.smul c _ ih
  | box _ _ ih ih' => exact cone_indep_bounds.box _ ih _ ih'
namespace span_structure
variable (G : span_structure Ξ h_dense_subspace ℬ S)
include G

theorem span_second_in_B (h : Span S x y) : y ∈ ℬ := by
  induction h with
  | gen hs => exact G.mem _ _ hs
  | zero => exact G.flat.zero
  | smul c _ ih => exact G.flat.smul c _ ih
  | box _ _ ih ih' => exact G.flat.box _ ih _ ih'
private theorem span_valuation_bound_span_relation_properties {u v : M.F} (boolean_component_weight : v ∈ ℬ) (huv : ∀ x y, S x y → inner_product_form v y ≤ inner_product_form u x)
    (h : Span S x y) : inner_product_form v y ≤ inner_product_form u x := by
  induction h with
  | gen hs => exact huv _ _ hs
  | zero => simp
  | smul c _ ih =>
    rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure]
    gcongr
  | box ha hb ih ih' =>
    rw [G.flat.add _ (G.span_second_in_B ha) _ (G.span_second_in_B hb) _ boolean_component_weight]
    exact (add_le_add ih ih').trans (additive_pairing _ _ _)
theorem span_valuation_cross_inequality (h : Span S x y) (h' : Span S x' y') : inner_product_form y y' ≤ inner_product_form x x' := by
  refine G.span_valuation_bound_span_relation_properties (G.span_second_in_B h) (fun a b hab => ?_) h'
  rw [inner_symm_normed_cone_structure y, inner_symm_normed_cone_structure x]
  exact G.span_valuation_bound_span_relation_properties (G.mem _ _ hab) (fun c d hcd => G.ge a b c d hab hcd) h
theorem span_implies_approximation_span_relation_properties (h : Span S x y) : corner_distance_structure Ξ x y := by
  induction h with
  | gen hs => exact G.Z_satisfies_relation _ _ hs
  | zero => exact corner_distance_structure.norm_self_le _ _
  | smul c _ ih => exact ih.smul c
  | box ha hb ih ih' =>
    exact (busemann_parallel_dist_comparison G.top_relation (G.transitive_via _ (G.span_second_in_B ha)) (G.transitive_via _ (G.span_second_in_B hb)) ih ih').2
      (G.span_valuation_cross_inequality ha hb)
theorem span_valuation_equality (h : Span S x y) (h' : Span S x' y') : inner_product_form x x' = inner_product_form y y' :=
  le_antisymm (busemann_parallel_dist_comparison G.top_relation (G.transitive_via _ (G.span_second_in_B h)) (G.transitive_via _ (G.span_second_in_B h'))
    (G.span_implies_approximation_span_relation_properties h) (G.span_implies_approximation_span_relation_properties h')).1 (G.span_valuation_cross_inequality h h')
theorem span_left_cancel (h : Span S x y) (h' : Span S x' y) : x = x' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, G.span_valuation_equality h h, G.span_valuation_equality h' h', G.span_valuation_equality h h']
  ring
theorem span_left_total_subsingleton : convex_hull_like_set {x | ∃ y, Span S x y} where
  zero := ⟨0, .zero⟩
  smul c _ := fun ⟨_, h⟩ => ⟨_, h.smul c⟩
  box _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ => ⟨_, h.box h'⟩
  add _ := fun ⟨_, h⟩ _ ⟨_, h'⟩ _ ⟨_, hz⟩ => by
    rw [G.span_valuation_equality hz (h.box h'), G.span_valuation_equality hz h, G.span_valuation_equality hz h',
      G.flat.add _ (G.span_second_in_B h) _ (G.span_second_in_B h') _ (G.span_second_in_B hz)]
end span_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds

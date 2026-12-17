module

public import Proofs.parallel_busemann_properties
public import Proofs.finsum_cone_properties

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
  H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair Ξ h_dense_subspace
  flat : convex_hull_like_set ℬ
  step_bound_transfer : ∀ y ∈ ℬ, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels Ξ h_dense_subspace y
  mem : ∀ x y, S x y → y ∈ ℬ
  of_target : ∀ x y, S x y → witt_congruence_pair Ξ x y
  ge : ∀ x y x' y', S x y → S x' y' → inner_product_form y y' ≤ inner_product_form x x'

variable {Ξ h_dense_subspace : M.F} {ℬ : Set M.F} {S : M.F → M.F → Prop} {x y x' y' : M.F}

theorem Span.box_finset_sum {σ : Type} {s : Finset σ} {u v : σ → M.F} (h : ∀ i ∈ s, Span S (u i) (v i)) :
    Span S (box_finset_sum s u) (box_finset_sum s v) := by
  have list : ∀ l : List σ, (∀ i ∈ l, Span S (u i) (v i)) →
      Span S ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) := fun l hl => by
    induction l with
    | nil => exact .zero
    | cons a l ih => exact .box (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)

theorem Span.span_source_in_set {𝒦 : Set M.F} (cone_indep_bounds : cone_structure_probabilistic_independence_bounds 𝒦) (hS : ∀ x y, S x y → x ∈ 𝒦) (h : Span S x y) : x ∈ 𝒦 := by
  induction h with
  | gen h => exact hS _ _ h
  | zero => exact cone_indep_bounds.zero
  | smul c _ ih => exact cone_indep_bounds.smul c _ ih
  | box _ _ ih ih' => exact cone_indep_bounds.box _ ih _ ih'

namespace span_structure
variable (G : span_structure Ξ h_dense_subspace ℬ S)
include G

theorem span_target_in_B (h : Span S x y) : y ∈ ℬ := by
  induction h with
  | gen h => exact G.mem _ _ h
  | zero => exact G.flat.zero
  | smul c _ ih => exact G.flat.smul c _ ih
  | box _ _ ih ih' => exact G.flat.box _ ih _ ih'

private theorem span_distance_bound {u v : M.F} (boolean_component_weight : v ∈ ℬ) (huv : ∀ x y, S x y → inner_product_form v y ≤ inner_product_form u x) (h : Span S x y) :
    inner_product_form v y ≤ inner_product_form u x := by
  induction h with
  | gen h => exact huv _ _ h
  | zero => simp
  | smul c _ ih => rw [bregman_smul_right, bregman_smul_right]; exact mul_le_mul_of_nonneg_left ih c.2
  | box h h' ih ih' =>
    rw [G.flat.add _ (G.span_target_in_B h) _ (G.span_target_in_B h') v boolean_component_weight]
    exact (add_le_add ih ih').trans (inner_add_le_right _ _ _)

theorem span_order_preservation (h : Span S x y) (h' : Span S x' y') : inner_product_form y y' ≤ inner_product_form x x' :=
  G.span_distance_bound (G.span_target_in_B h) (fun a b hab => by
    rw [dist_symm_normed_cone_structure y, dist_symm_normed_cone_structure x]
    exact G.span_distance_bound (G.mem a b hab) (fun c d hcd => G.ge a b c d hab hcd) h) h'

theorem span_relation_implies (h : Span S x y) : witt_congruence_pair Ξ x y := by
  induction h with
  | gen h => exact G.of_target _ _ h
  | zero => exact witt_congruence_pair.Le_refl Ξ 0
  | smul c _ ih => exact ih.smul c
  | box h h' ih ih' =>
    exact (approximate_congruence_biconditional G.H_dominates_image (G.step_bound_transfer _ (G.span_target_in_B h)) (G.step_bound_transfer _ (G.span_target_in_B h')) ih ih').2 (G.span_order_preservation h h')

theorem span_distance_equality (h : Span S x y) (h' : Span S x' y') : inner_product_form x x' = inner_product_form y y' :=
  le_antisymm (approximate_congruence_biconditional G.H_dominates_image (G.step_bound_transfer _ (G.span_target_in_B h)) (G.step_bound_transfer _ (G.span_target_in_B h')) (G.span_relation_implies h) (G.span_relation_implies h')).1
    (G.span_order_preservation h h')

theorem span_source_uniqueness (h : Span S x y) (h' : Span S x' y) : x = x' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_formula_geodesic_square_embedding, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, G.span_distance_equality h h, G.span_distance_equality h' h', G.span_distance_equality h h']
  ring

theorem span_zero_in_domain : convex_hull_like_set {x | ∃ y, Span S x y} where
  zero := ⟨0, .zero⟩
  smul := fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩
  box := fun _ ⟨_, h⟩ _ ⟨_, h'⟩ => ⟨_, h.box h'⟩
  add := fun _ ⟨_, h⟩ _ ⟨_, h'⟩ _ ⟨_, hz⟩ => by
    rw [G.span_distance_equality hz (h.box h'), G.span_distance_equality hz h, G.span_distance_equality hz h',
      G.flat.add _ (G.span_target_in_B h) _ (G.span_target_in_B h') _ (G.span_target_in_B hz)]
end span_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds

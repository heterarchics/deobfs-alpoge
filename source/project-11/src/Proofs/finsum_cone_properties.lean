module

public import Proofs.cone_partial_sum_bounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} {s : Finset σ} {u v : σ → X}

@[simp] theorem finsum_empty_is_zero (u : σ → X) : box_finset_sum ∅ u = 0 := by simp [box_finset_sum]
@[simp] theorem independent_family_singleton (a : σ) (u : σ → X) : box_finset_sum {a} u = u a := by simp [box_finset_sum]
theorem finsum_congr_probabilistic_independence_bounds (h : ∀ i ∈ s, u i = v i) : box_finset_sum s u = box_finset_sum s v := by
  rw [box_finset_sum, box_finset_sum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem finsum_smul_distrib_probabilistic_independence_bounds (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • box_finset_sum s u = box_finset_sum s fun i => c • u i := by
  unfold box_finset_sum
  induction s.toList with
  | nil => exact normed_smul_metric_space.norm_smul_zero c
  | cons a l ih => rw [List.map_cons, List.foldr_cons, smul_sup_x, ih, List.map_cons, List.foldr_cons]
theorem finsum_eq_zero_of_all_zero_probabilistic_independence_bounds (h : ∀ i ∈ s, u i = 0) : box_finset_sum s u = 0 := by
  rw [finsum_congr_probabilistic_independence_bounds (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by rw [h i hi, normed_smul_metric_space.norm_smul_zero], ← finsum_smul_distrib_probabilistic_independence_bounds,
    normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2]

end entropy_decomposition_determinant.probabilistic_independence_bounds

namespace entropy_decomposition_determinant.normed_smul_metric_space.convex_hull_like_set
open probabilistic_independence_bounds
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} {s : Finset σ} {u v : σ → X} {𝒦 : Set X}
  (h : convex_hull_like_set 𝒦)
include h

theorem cone_mem_cone : cone_structure_probabilistic_independence_bounds 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem finsum_mem_cone (hu : ∀ i ∈ s, u i ∈ 𝒦) : box_finset_sum s u ∈ 𝒦 := h.cone_mem_cone.box_finset_sum hu
theorem subset_cone_is_cone {h_filtration : Set X} (h' : cone_structure_probabilistic_independence_bounds h_filtration) (sub : h_filtration ⊆ 𝒦) : convex_hull_like_set h_filtration :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
set_option linter.unusedSectionVars false in
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, inner_product_form z x = inner_product_form z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_formula_geodesic_square_embedding, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← e y hy, e x hx, dist_symm_normed_cone_structure y x]
  ring
theorem pair_finsum_distrib {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) : inner_product_form z (box_finset_sum s u) = ∑ i ∈ s, inner_product_form z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [finset_barycenter_insert h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.finsum_mem_cone hs) z hz, ih hs,
      Finset.sum_insert ha]
theorem finsum_distrib (hu : ∀ i ∈ s, u i ∈ 𝒦) (boolean_component_weight : ∀ i ∈ s, v i ∈ 𝒦) :
    box_finset_sum s (fun i => u i ⊞₂ v i) = box_finset_sum s u ⊞₂ box_finset_sum s v := by
  have huv : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (boolean_component_weight i hi)
  refine h.ext (h.finsum_mem_cone huv) (h.box _ (h.finsum_mem_cone hu) _ (h.finsum_mem_cone boolean_component_weight)) fun z hz => ?_
  rw [h.add _ (h.finsum_mem_cone hu) _ (h.finsum_mem_cone boolean_component_weight) z hz, h.pair_finsum_distrib hz huv, h.pair_finsum_distrib hz hu, h.pair_finsum_distrib hz boolean_component_weight,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (boolean_component_weight i hi) z hz
theorem finsum_single_eq {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) : box_finset_sum s u = u a := by
  have mem : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => (eq_or_ne i a).elim (· ▸ hu) fun e => h0 i hi e ▸ h.zero
  refine h.ext (h.finsum_mem_cone mem) hu fun z hz => ?_
  rw [h.pair_finsum_distrib hz mem, Finset.sum_eq_single_of_mem a ha fun i hi e => by rw [h0 i hi e, inner_zero_left_normed_cone_structure_2]]
theorem finsum_fintype_prod {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    box_finset_sum Finset.univ w = box_finset_sum Finset.univ fun a => box_finset_sum Finset.univ fun b => w (a, b) := by
  have inner : ∀ a, (box_finset_sum Finset.univ fun b => w (a, b)) ∈ 𝒦 := fun a => h.finsum_mem_cone fun b _ => hw _
  refine h.ext (h.finsum_mem_cone fun q _ => hw q) (h.finsum_mem_cone fun a _ => inner a) fun z hz => ?_
  rw [h.pair_finsum_distrib hz fun q _ => hw q, h.pair_finsum_distrib hz fun a _ => inner a, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.pair_finsum_distrib hz fun b _ => hw _).symm
theorem finsum_range_eq_fin_univ {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    box_finset_sum (Finset.range n) w = box_finset_sum Finset.univ fun i : Fin n => w i := by
  have hr : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  refine h.ext (h.finsum_mem_cone hr) (h.finsum_mem_cone fun i _ => hw i i.2) fun z hz => ?_
  rw [h.pair_finsum_distrib hz hr, h.pair_finsum_distrib hz fun (i : Fin n) _ => hw i i.2, Finset.sum_range]
theorem finsum_equiv_comp {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : box_finset_sum Finset.univ u = box_finset_sum Finset.univ (u ∘ i) := by
  refine h.ext (h.finsum_mem_cone fun a _ => hu a) (h.finsum_mem_cone fun b _ => hu _) fun z hz => ?_
  rw [h.pair_finsum_distrib hz fun a _ => hu a, h.pair_finsum_distrib (u := u ∘ i) hz fun b _ => hu _]
  exact (Fintype.sum_of_injective i i.injective _ _ (fun a ha => by rw [h0 a ha, inner_zero_left_normed_cone_structure_2]) fun _ => rfl).symm
theorem add_add_comm_cone {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have hab := h.box a ha b hb
  have hcd := h.box c hc d hd
  have hac := h.box a ha c hc
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := h.box b hb d hd
  refine h.ext (h.box _ hab _ hcd) (h.box _ hac _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure) fun z hz => ?_
  rw [h.add _ hab _ hcd z hz, h.add _ hac _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure z hz, h.add a ha b hb z hz, h.add c hc d hd z hz,
    h.add a ha c hc z hz, h.add b hb d hd z hz]
  ring
theorem finsum_fin_two [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    box_finset_sum Finset.univ u = (u a ⊞₂ u b) ⊞₂ box_finset_sum ((Finset.univ.erase a).erase b) u := by
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [h.shift_assoc (hu a) (hu b) (h.finsum_mem_cone fun i _ => hu i),
    ← finset_barycenter_insert h (Finset.notMem_erase b _) fun i _ => hu i, Finset.insert_erase hb,
    ← finset_barycenter_insert h (Finset.notMem_erase a _) fun i _ => hu i, Finset.insert_erase (Finset.mem_univ a)]

end entropy_decomposition_determinant.normed_smul_metric_space.convex_hull_like_set

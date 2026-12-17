module

public import Proofs.convex_cone_partial_sums

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} {s : Finset σ} {u v : σ → X}

private theorem smul_foldr_commute (c : ℝ≥0) (l : List X) :
    c • l.foldr (· ⊞₂ ·) 0 = (l.map (c • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [normed_smul_metric_space.box_equivariant, ih]

@[simp] theorem finsum_empty_is_zero (u : σ → X) : span_of_finset_pairwise ∅ u = 0 := by simp [span_of_finset_pairwise]
@[simp] theorem finprod_singleton (a : σ) (u : σ → X) : span_of_finset_pairwise {a} u = u a := by simp [span_of_finset_pairwise]
theorem finite_sum_congruence_scaled_grid_lattice_3 (h : ∀ i ∈ s, u i = v i) : span_of_finset_pairwise s u = span_of_finset_pairwise s v := by
  unfold span_of_finset_pairwise
  rw [List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem scalar_mul_diameter (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • span_of_finset_pairwise s u = span_of_finset_pairwise s fun i => c • u i := by
  simp only [span_of_finset_pairwise, smul_foldr_commute, List.map_map]
  rfl
theorem finset_sum_eq_zero_of_all_zero (h : ∀ i ∈ s, u i = 0) : span_of_finset_pairwise s u = 0 := by
  rw [finite_sum_congruence_scaled_grid_lattice_3 (v := fun i => (0 : ℝ≥0) • u i) fun i hi => by simp [h i hi], ← scalar_mul_diameter,
    normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3]

end entropy_decomposition_determinant.probabilistic_independence_bounds

namespace entropy_decomposition_determinant.normed_smul_metric_space.convex_hull_like_set
open probabilistic_independence_bounds
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ : Type} {s : Finset σ} {u v : σ → X}
  {𝒦 : Set X} (h : convex_hull_like_set 𝒦)
include h

theorem cone_mem_cone : convex_cone_with_addition 𝒦 := ⟨h.zero, h.smul, h.box⟩
theorem finsum_mem_cone (hu : ∀ i ∈ s, u i ∈ 𝒦) : span_of_finset_pairwise s u ∈ 𝒦 := h.cone_mem_cone.span_of_finset_pairwise hu
theorem subset_cone_is_cone {h_filtration_3 : Set X} (h' : convex_cone_with_addition h_filtration_3) (sub : h_filtration_3 ⊆ 𝒦) : convex_hull_like_set h_filtration_3 :=
  ⟨h'.zero, h'.smul, h'.box, fun x hx y hy z hz => h.add x (sub hx) y (sub hy) z (sub hz)⟩
theorem ext {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (e : ∀ z ∈ 𝒦, fin_sum_inclusion z x = fin_sum_inclusion z y) : x = y := by
  have hxy : dist x y ^ 2 = 0 := by
    linarith [e x hx, e y hy, dist_sq_expansion_normed_cone_structure x y, norm_sq_eq_sq_norm x, norm_sq_eq_sq_norm y, hermitian_trace_form_symmetric y x]
  simpa using hxy
theorem pairing_finset_sum {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    fin_sum_inclusion z (span_of_finset_pairwise s u) = ∑ i ∈ s, fin_sum_inclusion z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [weighted_avg_insert_decompose h ha hu, h.add _ (hu a (Finset.mem_insert_self a s)) _ (h.finsum_mem_cone hs) z hz,
      ih hs, Finset.sum_insert ha]
theorem finset_sum_distributes_over_binary_op (hu : ∀ i ∈ s, u i ∈ 𝒦) (boolean_component_weight : ∀ i ∈ s, v i ∈ 𝒦) :
    span_of_finset_pairwise s (fun i => u i ⊞₂ v i) = span_of_finset_pairwise s u ⊞₂ span_of_finset_pairwise s v := by
  have hw : ∀ i ∈ s, u i ⊞₂ v i ∈ 𝒦 := fun i hi => h.box _ (hu i hi) _ (boolean_component_weight i hi)
  refine h.ext (h.finsum_mem_cone hw) (h.box _ (h.finsum_mem_cone hu) _ (h.finsum_mem_cone boolean_component_weight)) fun z hz => ?_
  rw [h.pairing_finset_sum hz hw, h.add _ (h.finsum_mem_cone hu) _ (h.finsum_mem_cone boolean_component_weight) z hz, h.pairing_finset_sum hz hu,
    h.pairing_finset_sum hz boolean_component_weight, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h.add _ (hu i hi) _ (boolean_component_weight i hi) z hz
theorem finprod_single {a : σ} (ha : a ∈ s) (hu : u a ∈ 𝒦) (h0 : ∀ i ∈ s, i ≠ a → u i = 0) :
    span_of_finset_pairwise s u = u a := by
  have hu' : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => by
    by_cases hia : i = a
    · rw [hia]; exact hu
    · rw [h0 i hi hia]; exact h.zero
  refine h.ext (h.finsum_mem_cone hu') hu fun z hz => ?_
  rw [h.pairing_finset_sum hz hu']
  exact Finset.sum_eq_single_of_mem a ha fun i hi kernel_nonzero => by rw [h0 i hi kernel_nonzero, inner_zero_right_normed_cone_structure_3]
theorem finset_sum_fubini {τ : Type} [Fintype σ] [Fintype τ] {w : σ × τ → X} (hw : ∀ q, w q ∈ 𝒦) :
    span_of_finset_pairwise Finset.univ w = span_of_finset_pairwise Finset.univ fun a => span_of_finset_pairwise Finset.univ fun b => w (a, b) := by
  have opaque_X_property_from_group_data : ∀ a ∈ (Finset.univ : Finset σ), span_of_finset_pairwise Finset.univ (fun b : τ => w (a, b)) ∈ 𝒦 :=
    fun a _ => h.finsum_mem_cone fun b _ => hw (a, b)
  refine h.ext (h.finsum_mem_cone fun q _ => hw q) (h.finsum_mem_cone opaque_X_property_from_group_data) fun z hz => ?_
  rw [h.pairing_finset_sum hz fun q _ => hw q, h.pairing_finset_sum hz opaque_X_property_from_group_data, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (h.pairing_finset_sum hz fun b _ => hw (a, b)).symm
theorem finset_range_eq_fin_univ {n : ℕ} {w : ℕ → X} (hw : ∀ i < n, w i ∈ 𝒦) :
    span_of_finset_pairwise (Finset.range n) w = span_of_finset_pairwise Finset.univ fun i : Fin n => w i := by
  have h1 : ∀ i ∈ Finset.range n, w i ∈ 𝒦 := fun i hi => hw i (Finset.mem_range.1 hi)
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin n)), w i ∈ 𝒦 := fun i _ => hw i i.2
  refine h.ext (h.finsum_mem_cone h1) (h.finsum_mem_cone h2) fun z hz => ?_
  rw [h.pairing_finset_sum hz h1, h.pairing_finset_sum hz h2, Fin.sum_univ_eq_sum_range (fun i => fin_sum_inclusion z (w i))]
theorem finset_sum_embedding {τ : Type} [Fintype σ] [Fintype τ] (i : τ ↪ σ) (hu : ∀ a, u a ∈ 𝒦)
    (h0 : ∀ a ∉ Set.range i, u a = 0) : span_of_finset_pairwise Finset.univ u = span_of_finset_pairwise Finset.univ (u ∘ i) := by
  refine h.ext (h.finsum_mem_cone fun a _ => hu a) (h.finsum_mem_cone fun b _ => hu (i b)) fun z hz => ?_
  rw [h.pairing_finset_sum hz fun a _ => hu a, h.pairing_finset_sum (u := u ∘ i) hz fun b _ => hu (i b)]
  have hs : ∑ a ∈ Finset.univ.map i, fin_sum_inclusion z (u a) = ∑ a, fin_sum_inclusion z (u a) :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
      rw [h0 a (by simpa using ha), inner_zero_right_normed_cone_structure_3]
  rw [← hs]
  exact Finset.sum_map _ _ _
theorem parallelogram_law_multilinear_form_constructions {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦) (hd : d ∈ 𝒦) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  have m := h.box
  refine h.ext (m _ (m _ ha _ hb) _ (m _ hc _ hd)) (m _ (m _ ha _ hc) _ (m _ hb _ hd))
    fun z hz => ?_
  rw [h.add _ (m _ ha _ hb) _ (m _ hc _ hd) z hz, h.add _ (m _ ha _ hc) _ (m _ hb _ hd) z hz,
    h.add _ ha _ hb z hz, h.add _ hc _ hd z hz, h.add _ ha _ hc z hz, h.add _ hb _ hd z hz]
  ring
theorem fin2_sum_eq_binary_op [Fintype σ] [DecidableEq σ] {a b : σ} (hab : a ≠ b) (hu : ∀ i, u i ∈ 𝒦) :
    span_of_finset_pairwise Finset.univ u = (u a ⊞₂ u b) ⊞₂ span_of_finset_pairwise ((Finset.univ.erase a).erase b) u := by
  have hm : ∀ i ∈ (Finset.univ : Finset σ), u i ∈ 𝒦 := fun i _ => hu i
  have hr : ∀ i ∈ (Finset.univ.erase a).erase b, u i ∈ 𝒦 := fun i _ => hu i
  have hab' := h.box _ (hu a) _ (hu b)
  refine h.ext (h.finsum_mem_cone hm) (h.box _ hab' _ (h.finsum_mem_cone hr)) fun z hz => ?_
  rw [h.pairing_finset_sum hz hm, h.add _ hab' _ (h.finsum_mem_cone hr) z hz, h.add _ (hu a) _ (hu b) z hz,
    h.pairing_finset_sum hz hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
  ring

end entropy_decomposition_determinant.normed_smul_metric_space.convex_hull_like_set

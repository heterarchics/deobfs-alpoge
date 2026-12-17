module

public import Proofs.transport_cost_inner_product
public import Proofs.finsum_cone_properties

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ τ : Type}

namespace normed_smul_metric_space.convex_hull_like_set
variable {𝒦 : Set X} (h : convex_hull_like_set 𝒦)
include h
theorem sum_eq_by_coefficient_agreement {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (frame_derivative_formula : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, inner_product_form z (u i) = ∑ i ∈ t, inner_product_form z (v i)) : box_finset_sum s u = box_finset_sum t v :=
  h.ext (h.finsum_mem_cone hu) (h.finsum_mem_cone frame_derivative_formula) fun z hz => by rw [h.pair_finsum_distrib hz hu, h.pair_finsum_distrib hz frame_derivative_formula, e z hz]
theorem double_sum_commute_cone_finite_sum {s : Finset σ} {t : Finset τ} {u : σ → τ → X} (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (box_finset_sum s fun i => box_finset_sum t fun k => u i k) = box_finset_sum t fun k => box_finset_sum s fun i => u i k := by
  refine h.sum_eq_by_coefficient_agreement (fun i hi => h.finsum_mem_cone (hu i hi)) (fun k hk => h.finsum_mem_cone fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.pair_finsum_distrib hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.pair_finsum_distrib hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem sum_over_disjoint_union [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) :
    box_finset_sum (s ∪ t) u = box_finset_sum s u ⊞₂ box_finset_sum t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.finsum_mem_cone hu) (h.box _ (h.finsum_mem_cone hs) _ (h.finsum_mem_cone ht)) fun z hz => ?_
  rw [h.add _ (h.finsum_mem_cone hs) _ (h.finsum_mem_cone ht) _ hz, h.pair_finsum_distrib hz hu, h.pair_finsum_distrib hz hs, h.pair_finsum_distrib hz ht,
    Finset.sum_union hd]
theorem sum_map_embedding (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    box_finset_sum (t.map f) u = box_finset_sum t fun i => u (f i) :=
  h.sum_eq_by_coefficient_agreement (by simpa using hu) hu fun z _ => Finset.sum_map t f fun i => inner_product_form z (u i)
theorem inner_product_of_sums {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (frame_derivative_formula : ∀ i ∈ t, v i ∈ 𝒦) : inner_product_form (box_finset_sum s u) (box_finset_sum t v) = ∑ i ∈ s, ∑ k ∈ t, inner_product_form (u i) (v k) := by
  rw [dist_symm_normed_cone_structure, h.pair_finsum_distrib (h.finsum_mem_cone frame_derivative_formula) hu]
  exact Finset.sum_congr rfl fun i hi => by rw [dist_symm_normed_cone_structure, h.pair_finsum_distrib (hu i hi) frame_derivative_formula]
end normed_smul_metric_space.convex_hull_like_set

namespace probabilistic_independence_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
theorem constant_sum_scalar (s : Finset σ) (x : M.F) : (box_finset_sum s fun _ => x) = (s.card : ℝ≥0) • x := by
  have flat := cone_span_is_submonoid x x
  have mem : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := ⟨1, 0, by simp⟩
  refine flat.ext (flat.finsum_mem_cone fun _ _ => mem) (flat.smul _ _ mem) fun z hz => ?_
  rw [flat.pair_finsum_distrib hz fun _ _ => mem, bregman_smul_right]
  simp
theorem sum_fin_two (u : Fin 2 → M.F) : box_finset_sum Finset.univ u = u 0 ⊞₂ u 1 := by
  have flat := cone_span_is_submonoid (u 0) (u 1)
  have m₀ : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨1, 0, by simp⟩
  have m₁ : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨0, 1, by simp⟩
  have mem := fun (i : Fin 2) (_ : i ∈ Finset.univ) => (Fin.forall_fin_two (p := fun i => u i ∈ _)).2 ⟨m₀, m₁⟩ i
  refine flat.ext (flat.finsum_mem_cone mem) (flat.box _ m₀ _ m₁) fun z hz => ?_
  rw [flat.pair_finsum_distrib hz mem, flat.add _ m₀ _ m₁ _ hz, Fin.sum_univ_two]
end probabilistic_independence_bounds

end entropy_decomposition_determinant

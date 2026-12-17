module

public import Proofs.shifted_distance_inner_product
public import Proofs.finset_sum_cone_lemmas

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {σ τ : Type}

namespace normed_smul_metric_space.convex_hull_like_set
variable {𝒦 : Set X} (h : convex_hull_like_set 𝒦)
include h
theorem sum_equality_from_pairing {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (boolean_component_weight : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, inner_product_form z (u i) = ∑ i ∈ t, inner_product_form z (v i)) :
    span_of_finset_pairwise s u = span_of_finset_pairwise t v :=
  h.ext (h.finsum_mem_cone hu) (h.finsum_mem_cone boolean_component_weight) fun z hz => by
    rw [h.pairing_finset_sum hz hu, h.pairing_finset_sum hz boolean_component_weight, e z hz]
theorem sum_commute {s : Finset σ} {t : Finset τ} {u : σ → τ → X}
    (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (span_of_finset_pairwise s fun i => span_of_finset_pairwise t fun k => u i k) = span_of_finset_pairwise t fun k => span_of_finset_pairwise s fun i => u i k := by
  refine h.sum_equality_from_pairing (fun i hi => h.finsum_mem_cone (hu i hi))
    (fun k hk => h.finsum_mem_cone fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.pairing_finset_sum hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.pairing_finset_sum hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem sum_disjoint_union_cone_finite_sum [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X}
    (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) : span_of_finset_pairwise (s ∪ t) u = span_of_finset_pairwise s u ⊞₂ span_of_finset_pairwise t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.finsum_mem_cone hu) (h.box _ (h.finsum_mem_cone hs) _ (h.finsum_mem_cone ht)) fun z hz => ?_
  rw [h.add _ (h.finsum_mem_cone hs) _ (h.finsum_mem_cone ht) z hz, h.pairing_finset_sum hz hu, h.pairing_finset_sum hz hs,
    h.pairing_finset_sum hz ht, Finset.sum_union hd]
theorem sum_embedding_map (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    span_of_finset_pairwise (t.map f) u = span_of_finset_pairwise t fun i => u (f i) := by
  have hu' : ∀ i ∈ t.map f, u i ∈ 𝒦 := by
    simpa only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] using hu
  exact h.sum_equality_from_pairing hu' hu fun z _ => Finset.sum_map t f _
theorem pairing_of_sums_expansion {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (boolean_component_weight : ∀ i ∈ t, v i ∈ 𝒦) : inner_product_form (span_of_finset_pairwise s u) (span_of_finset_pairwise t v) = ∑ i ∈ s, ∑ k ∈ t, inner_product_form (u i) (v k) := by
  rw [h.pairing_finset_sum (h.finsum_mem_cone hu) boolean_component_weight, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_symm_normed_cone_structure, h.pairing_finset_sum (boolean_component_weight k hk) hu]
  exact Finset.sum_congr rfl fun i _ => inner_symm_normed_cone_structure _ _
end normed_smul_metric_space.convex_hull_like_set

namespace probabilistic_independence_bounds
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
theorem finsum_const (s : Finset σ) (x : M.F) : (span_of_finset_pairwise s fun _ => x) = (s.card : ℝ≥0) • x := by
  have hp := convex_hull_of_two_points x x
  have mem : ∀ c : ℝ≥0, c • x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} :=
    fun c => ⟨c, 0, by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right]⟩
  have hx : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := by simpa using mem 1
  refine hp.ext (hp.finsum_mem_cone fun _ _ => hx) (mem _) fun z hz => ?_
  rw [hp.pairing_finset_sum hz fun _ _ => hx, inner_smul_right_normed_cone_structure, Finset.sum_const, nsmul_eq_mul]
  rfl
theorem fin_two_sum_eq_pair_add (u : Fin 2 → M.F) : span_of_finset_pairwise Finset.univ u = u 0 ⊞₂ u 1 := by
  have hp := convex_hull_of_two_points (u 0) (u 1)
  have h0 : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} :=
    ⟨1, 0, by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, op_zero_right, one_smul]⟩
  have h1 : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} :=
    ⟨0, 1, by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, midpoint_zero_left, one_smul]⟩
  have hu : ∀ i, u i ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := fun i => by
    fin_cases i
    exacts [h0, h1]
  rw [show (Finset.univ : Finset (Fin 2)) = insert 0 {1} by decide,
    independent_sum_insert hp (by decide) fun i _ => hu i, finprod_singleton]
end probabilistic_independence_bounds

end entropy_decomposition_determinant

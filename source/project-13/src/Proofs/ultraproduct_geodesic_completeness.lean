module

public import Proofs.cauchy_convergence_complete
public import Proofs.geodesic_convexity_uniqueness
public import Proofs.convex_projection_geometry

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.ultraproduct_completeness
open ultraproduct_metric_quotient katet_metric_space
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
variable [∀ i, katet_metric_space (X i)]

omit [∀ i, katet_metric_space (X i)] in
theorem tendsto_sq_dist_ultraproduct (x y : ultrafilter_bounded_data 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰 (𝓝 (dist (mk x) (mk y) ^ 2)) := by
  simpa only [mul_pow, sq_abs] using (distance_tendsto x y).pow 2

theorem ultraproduct_geodesic_existence (x y : ultrafilter_bounded_data 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : ultrafilter_bounded_data 𝒰 X o s, ∀ i, z.val i = is_isometric_embedding_convex_comb (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => is_isometric_embedding_convex_comb (x.val i) (y.val i) t,
    bounded_distance_implies_bounded_to_origin x ((weighted_dist_bounded_by_metric_plus_one x y).mono fun i hi => le_trans ?_ hi)⟩, fun _ => rfl⟩
  rw [dist_comm, geodesic_dist_from_start _ _ ht]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg ht.2) (abs_nonneg _)

theorem convexity_inequality_geodesic (x y z : ultrafilter_bounded_data 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = is_isometric_embedding_convex_comb (x.val i) (y.val i) t) (p : ultraproduct_metric_quotient 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 - t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendsto_sq_dist_ultraproduct w z) ((((tendsto_sq_dist_ultraproduct w x).const_mul (1 - t)).add
    ((tendsto_sq_dist_ultraproduct w y).const_mul t)).sub ((tendsto_sq_dist_ultraproduct x y).const_mul (t * (1 - t)))) fun i => ?_
  rw [h i]
  exact (mul_le_mul_of_nonneg_left (convex_combination_distance_bound_convex_geometry_busemann_2 (x.val i) (y.val i) (w.val i) ht) (sq_nonneg (s i))).trans_eq (by ring)

theorem ultraproduct_is_complete : katet_metric_space (ultraproduct_metric_quotient 𝒰 X o s) where
  toCompleteSpace := complete_space_pi_type
  triangle_ineq_x p q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨z, hz⟩ := ultraproduct_geodesic_existence x y ht
    exact ⟨mk z, fun w => (convexity_inequality_geodesic x y z ht hz w).trans_eq (by ring)⟩

end entropy_decomposition_determinant.ultraproduct_completeness

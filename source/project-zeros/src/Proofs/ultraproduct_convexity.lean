module

public import Proofs.ultraproduct_completeness
public import Proofs.geodesic_point_characterization
public import Proofs.convex_projection_geometry_2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.ultraproduct_completeness
open ultraproduct_metric_quotient katet_metric_space
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
  {s : I → ℝ}
variable [∀ i, katet_metric_space (X i)]

omit [∀ i, katet_metric_space (X i)] in
theorem tendsto_sq_dist_in_ultra_product (x y : ultrafilter_bounded_data 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰
      (𝓝 (dist (mk x) (mk y) ^ 2)) :=
  ((lift_distance_convergence x y).pow 2).congr fun i => by rw [mul_pow, sq_abs]

theorem ultraproduct_convex_comb_exists (x y : ultrafilter_bounded_data 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : ultrafilter_bounded_data 𝒰 X o s, ∀ i, z.val i = convex_comb_preserved (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => convex_comb_preserved (x.val i) (y.val i) t,
    bounded_dist_implies_bounded_to_basepoint x (D := dist (mk x) (mk y) + 1) ((weighted_dist_eventually_le_metric_plus_one x y).mono fun i hi => ?_)⟩,
    fun _ => rfl⟩
  rw [dist_comm, geodesic_distance_property _ _ ht]
  calc |s i| * (t * dist (x.val i) (y.val i)) ≤ |s i| * dist (x.val i) (y.val i) := by
        gcongr; exact mul_le_of_le_one_left dist_nonneg ht.2
    _ ≤ _ := hi

theorem convexity_inequality_ultraproduct (x y z : ultrafilter_bounded_data 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = convex_comb_preserved (x.val i) (y.val i) t) (p : ultraproduct_metric_quotient 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 -
        t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ : ∃ w : ultrafilter_bounded_data 𝒰 X o s, ultraproduct_metric_quotient.mk w = p := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendsto_sq_dist_in_ultra_product w z)
    ((((tendsto_sq_dist_in_ultra_product w x).const_mul (1 - t)).add ((tendsto_sq_dist_in_ultra_product w y).const_mul t)).sub
      ((tendsto_sq_dist_in_ultra_product x y).const_mul (t * (1 - t)))) fun i => ?_
  have derivation_valuation_transfer_from_hypotheses := convex_combination_distance_bound_convex_geometry_busemann_2 (x.val i) (y.val i) (w.val i) ht
  rw [← h i] at derivation_valuation_transfer_from_hypotheses
  have := mul_le_mul_of_nonneg_left derivation_valuation_transfer_from_hypotheses (sq_nonneg (s i))
  linarith

theorem ultraproduct_is_nonempty : katet_metric_space (ultraproduct_metric_quotient 𝒰 X o s) := by
  refine { toCompleteSpace := ultraproduct_complete_space, triangle_ineq_x := fun x y => ?_ }
  obtain ⟨x, rfl⟩ : ∃ x' : ultrafilter_bounded_data 𝒰 X o s, ultraproduct_metric_quotient.mk x' = x := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ : ∃ y' : ultrafilter_bounded_data 𝒰 X o s, ultraproduct_metric_quotient.mk y' = y := SeparationQuotient.surjective_mk y
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  obtain ⟨z, hz⟩ := ultraproduct_convex_comb_exists x y ht
  refine ⟨mk z, fun p => ?_⟩
  have := convexity_inequality_ultraproduct x y z ht hz p
  linarith

end entropy_decomposition_determinant.ultraproduct_completeness

module

public import Proofs.weighted_ultraproduct_metric
public import Proofs.normed_cone_structure_laws

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace ultraproduct_metric_quotient
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, normed_smul_metric_space (X i)] {s : I → ℝ}
theorem scaled_sequence_bounded (a : ℝ≥0) (x : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h : dist (a • x.val i) 0 = a * dist (x.val i) 0 := normed_smul_metric_space.norm_smul_normed_cone_structure a (x.val i)
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def scalar_multiply_sequence (a : ℝ≥0) (x : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, scaled_sequence_bounded a x⟩
private theorem scalar_multiply_distance_scales (a : ℝ≥0) (x y : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) :
    dist (mk (scalar_multiply_sequence a x)) (mk (scalar_multiply_sequence a y)) = a * dist (mk x) (mk y) :=
  tendsto_nhds_unique (distance_tendsto _ _) (((distance_tendsto x y).const_mul (a : ℝ)).congr fun i => by
    simp only [scalar_multiply_sequence, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]; ring)
theorem scalar_multiply_inseparable_preserved (a : ℝ≥0) (x y : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (scalar_multiply_sequence a x) = mk (scalar_multiply_sequence a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  exact eq_of_dist_eq_zero (by rw [scalar_multiply_distance_scales, hxy, dist_self, mul_zero])
def smul (a : ℝ≥0) : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s → ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (scalar_multiply_sequence a x)) (scalar_multiply_inseparable_preserved a)
def zero_2 : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem ultrametric_quotient_one_smul (x : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := ultraproduct_mk_surjective x
  exact eventually_eq_implies_mk_eq (.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem ultrametric_quotient_mul_smul (a b : ℝ≥0) (x : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) : smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := ultraproduct_mk_surjective x
  exact eventually_eq_implies_mk_eq (.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) : smul 0 x = zero_2 := by
  obtain ⟨x, rfl⟩ := ultraproduct_mk_surjective x
  exact eventually_eq_implies_mk_eq (.of_forall fun i => normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 (x.val i))
theorem ultrametric_quotient_smul_dist (a : ℝ≥0) (x y : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) : dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := ultraproduct_mk_surjective x
  obtain ⟨y, rfl⟩ := ultraproduct_mk_surjective y
  exact scalar_multiply_distance_scales a x y
theorem ultrametric_quotient_smul_dist_two (a b : ℝ≥0) (x : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x zero_2 := by
  obtain ⟨x, rfl⟩ := ultraproduct_mk_surjective x
  exact tendsto_nhds_unique (distance_tendsto (scalar_multiply_sequence a x) (scalar_multiply_sequence b x))
    (((distance_tendsto x _).const_mul |(a:ℝ) - b|).congr fun i => by simp only [scalar_multiply_sequence, normed_smul_metric_space.dist_smul_eq]; ring)
end ultraproduct_metric_quotient
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, normed_smul_metric_space (X i)]
    (s : I → ℝ) : normed_smul_metric_space (ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) where
  zero := ultraproduct_metric_quotient.zero_2
  smul := ultraproduct_metric_quotient.smul
  one_smul := ultraproduct_metric_quotient.ultrametric_quotient_one_smul
  mul_smul := ultraproduct_metric_quotient.ultrametric_quotient_mul_smul
  zero_smul' := ultraproduct_metric_quotient.zero_smul'
  ultrametric_quotient_smul_dist := ultraproduct_metric_quotient.ultrametric_quotient_smul_dist
  dist_smul_eq := ultraproduct_metric_quotient.ultrametric_quotient_smul_dist_two
namespace ultraproduct_metric_quotient
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, normed_smul_metric_space (X i)] {s : I → ℝ}
open normed_smul_metric_space
theorem smul_mk_commutes (a : ℝ≥0) (x : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) : a • mk x = mk (scalar_multiply_sequence a x) := rfl
theorem ultrametric_quotient_zero_mk : (0 : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendsto_evaluation_at_limit (x : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * norm_from_origin (x.val i)) 𝒰 (𝓝 (norm_from_origin (mk x))) := distance_tendsto x ⟨fun _ => 0, 0, by simp⟩
theorem inner_product_tendsto (x y : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * inner_product_form (x.val i) (y.val i)) 𝒰 (𝓝 (inner_product_form (mk x) (mk y))) := by
  refine (((((tendsto_evaluation_at_limit x).pow 2).add ((tendsto_evaluation_at_limit y).pow 2)).sub ((distance_tendsto x y).pow 2)).div_const 2).congr
    fun i => ?_
  simp only [inner_product_form, mul_pow, sq_abs]
  ring
theorem ultrametric_quotient_add_lift [∀ i, katet_metric_space (X i)] (x y : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) :
    ∃ z : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s, (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  obtain ⟨m, hm⟩ := ultraproduct_geodesic_existence x y (t := 1 / 2) (by norm_num)
  refine ⟨scalar_multiply_sequence 2 m, fun i => congrArg ((2 : ℝ≥0) • ·) (hm i), ?_⟩
  rw [box, katet_metric_space.mid, ultraproduct_geodesic_compatibility x y m (by norm_num) hm, smul_mk_commutes]
end ultraproduct_metric_quotient

end entropy_decomposition_determinant

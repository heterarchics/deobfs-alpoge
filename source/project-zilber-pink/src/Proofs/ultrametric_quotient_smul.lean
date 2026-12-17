module

public import Proofs.ultraproduct_lipschitz
public import Proofs.normed_cone_structure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace ultraproduct_metric_quotient
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, normed_smul_metric_space (X i)] {s : I → ℝ}
theorem bounded_smul_in_ultrafilter (a : ℝ≥0) (x : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h := normed_smul_metric_space.norm_smul_nnreal a (x.val i)
  simp only [normed_smul_metric_space.p_adic_norm_formula] at h
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def scalar_multiply_sequence (a : ℝ≥0) (x : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, bounded_smul_in_ultrafilter a x⟩
private theorem dist_smul_eq_mul_dist_ultraproduct_metric_quotient (a : ℝ≥0) (x y : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) :
    dist (mk (scalar_multiply_sequence a x)) (mk (scalar_multiply_sequence a y)) = a * dist (mk x) (mk y) := by
  refine tendsto_nhds_unique (lift_distance_convergence _ _) (((lift_distance_convergence x y).const_mul (a : ℝ)).congr
    fun i => ?_)
  show _ = |s i| * dist (a • x.val i) (a • y.val i)
  rw [normed_smul_metric_space.dist_smul_nnreal]
  ring
theorem smul_respects_inseparable (a : ℝ≥0) (x y : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (scalar_multiply_sequence a x) = mk (scalar_multiply_sequence a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  rw [← dist_eq_zero, dist_smul_eq_mul_dist_ultraproduct_metric_quotient, hxy, dist_self, mul_zero]
def smul (a : ℝ≥0) : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s → ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (scalar_multiply_sequence a x)) (smul_respects_inseparable a)
def integrable_zero_2 : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem smul_one_eq_id_ultraproduct_metric_quotient (x : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := ultraproduct_mk_surjective x
  show mk (scalar_multiply_sequence 1 x) = mk x
  exact mk_eq_of_eventually_eq (Eventually.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem smul_mul_compat_ultraproduct_metric_quotient (a b : ℝ≥0) (x : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) :
    smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := ultraproduct_mk_surjective x
  show mk (scalar_multiply_sequence (a * b) x) = mk (scalar_multiply_sequence a (scalar_multiply_sequence b x))
  exact mk_eq_of_eventually_eq (Eventually.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) : smul 0 x = integrable_zero_2 := by
  obtain ⟨x, rfl⟩ := ultraproduct_mk_surjective x
  show mk (scalar_multiply_sequence 0 x) = mk ⟨fun _ => 0, 0, by simp⟩
  exact mk_eq_of_eventually_eq (Eventually.of_forall fun i => normed_smul_metric_space.zero_smul' (x.val i))
theorem dist_smul_eq_mul_dist_v2 (a : ℝ≥0) (x y : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := ultraproduct_mk_surjective x
  obtain ⟨y, rfl⟩ := ultraproduct_mk_surjective y
  exact dist_smul_eq_mul_dist_ultraproduct_metric_quotient a x y
theorem dist_smul_eq_abs_diff_mul_dist (a b : ℝ≥0) (x : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x integrable_zero_2 := by
  obtain ⟨x, rfl⟩ := ultraproduct_mk_surjective x
  refine tendsto_nhds_unique (lift_distance_convergence (scalar_multiply_sequence a x) (scalar_multiply_sequence b x))
    (((lift_distance_convergence x ⟨fun _ => 0, 0, by simp⟩).const_mul _).congr fun i => ?_)
  show |(a:ℝ) - b| * (|s i| * dist (x.val i) 0) = |s i| * dist (a • x.val i) (b • x.val i)
  rw [normed_smul_metric_space.dist_smul_eq]
  ring
end ultraproduct_metric_quotient
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, normed_smul_metric_space (X i)]
    (s : I → ℝ) : normed_smul_metric_space (ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) where
  zero := ultraproduct_metric_quotient.integrable_zero_2
  smul := ultraproduct_metric_quotient.smul
  one_smul := ultraproduct_metric_quotient.smul_one_eq_id_ultraproduct_metric_quotient
  mul_smul := ultraproduct_metric_quotient.smul_mul_compat_ultraproduct_metric_quotient
  zero_smul' := ultraproduct_metric_quotient.zero_smul'
  dist_smul_eq_mul_dist_v2 := ultraproduct_metric_quotient.dist_smul_eq_mul_dist_v2
  dist_smul_eq := ultraproduct_metric_quotient.dist_smul_eq_abs_diff_mul_dist
namespace ultraproduct_metric_quotient
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, normed_smul_metric_space (X i)] {s : I → ℝ}
open normed_smul_metric_space
theorem smul_mk_commutes (a : ℝ≥0) (x : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) : a • mk x = mk (scalar_multiply_sequence a x) := rfl
theorem zero_eq_const_zero : (0 : ultraproduct_metric_quotient 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendsto_norm_smul_seq (x : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * p_adic_norm_formula (x.val i)) 𝒰 (𝓝 (p_adic_norm_formula (mk x))) := by
  simp only [p_adic_norm_formula]
  rw [zero_eq_const_zero]
  exact lift_distance_convergence x _
theorem binary_op_continuous (x y : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * fin_sum_inclusion (x.val i) (y.val i)) 𝒰 (𝓝 (fin_sum_inclusion (mk x) (mk y))) := by
  have h := ((((tendsto_norm_smul_seq x).pow 2).add ((tendsto_norm_smul_seq y).pow 2)).sub
    ((lift_distance_convergence x y).pow 2)).div_const 2
  refine h.congr fun i => ?_
  simp only [fin_sum_inclusion, mul_pow, sq_abs]
  ring
theorem add_lifts_to_ultraproduct [∀ i, katet_metric_space (X i)] (x y : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s) :
    ∃ z : ultrafilter_bounded_data 𝒰 X (fun _ => 0) s,
      (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨m, hm⟩ := ultraproduct_convex_comb_exists x y ht
  refine ⟨scalar_multiply_sequence 2 m, fun i => ?_, ?_⟩
  · show (2 : ℝ≥0) • m.val i = (2 : ℝ≥0) • katet_metric_space.to_transfer_data (x.val i) (y.val i) (1 / 2)
    rw [hm]
  · show (2 : ℝ≥0) • katet_metric_space.to_transfer_data (mk x) (mk y) (1 / 2) = mk (scalar_multiply_sequence 2 m)
    rw [ultraproduct_convex_comb x y m ht hm]
    rfl
end ultraproduct_metric_quotient

end entropy_decomposition_determinant

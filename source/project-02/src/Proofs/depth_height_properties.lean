module

public import Proofs.scaled_metric_witness
import Proofs.evaluation_lipschitz_scaling
import Proofs.ultrafilter_asymptotic_scaling
import Proofs.approximation_height_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space approximation_height
namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)
private theorem height_set_nonempty (x : S.X) : {r | ∃ y, S.homogeneous_eval_membership_relation y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.rep_satisfies_homogeneous_polynomial_eval x, rfl⟩
private theorem heights_nonnegative (x : S.X) : ∀ r ∈ {r | ∃ y, S.homogeneous_eval_membership_relation y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (ext_is_good.ht_well_defined_and_nonneg h.1).2

theorem depth_bounded_by_height {x : S.X} {y} (h : S.homogeneous_eval_membership_relation y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.heights_nonnegative x⟩ ⟨y, h, rfl⟩
theorem depth_achieved_by_height (x : S.X) : ∃ y, S.homogeneous_eval_membership_relation y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := density_height_bound (S.rep_satisfies_homogeneous_polynomial_eval x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.height_set_nonempty x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.depth_bounded_by_height rep)⟩
theorem depth_witness_with_bound {a : ℝ≥0} {x : S.X} (hx : x ∈ S.bounded_function_subalgebra a) :
    ∃ y, S.homogeneous_eval_membership_relation y x.1 ∧ S.ht y = S.D x ∧ ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.depth_achieved_by_height x
  obtain ⟨y', aeval_support_subset_expansion, le, approximation_step_frobenius_approximation_convergence⟩ := existence_bounded_height_approximant rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (asymptotic_bounds_and_scaling.nat_ceil_shift_is_O_j_pow_one_tenth (fun i => by positivity) ((asymptotic_bounds_and_scaling.lam_is_O_j_pow_one_tenth S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', aeval_support_subset_expansion, (le.trans_eq least).antisymm (S.depth_bounded_by_height aeval_support_subset_expansion), approximation_step_frobenius_approximation_convergence⟩
theorem depth_nonnegative (x : S.X) : 0 ≤ S.D x := le_csInf (S.height_set_nonempty x) (S.heights_nonnegative x)
private theorem depth_scalar_mul_submultiplicative (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, rep, least⟩ := S.depth_achieved_by_height x
  obtain ⟨y', aeval_support_subset_expansion, le, -⟩ := rep.smul t
  exact (S.depth_bounded_by_height (x := t • x) aeval_support_subset_expansion).trans (least ▸ le)
theorem D_smul_scaling (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine (S.depth_scalar_mul_submultiplicative t x).antisymm ?_
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [NNReal.coe_zero, zero_mul] using S.depth_nonnegative _
  · have back := S.depth_scalar_mul_submultiplicative t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 ht.bot_lt)).1 back
private theorem depth_group_action_subinvariant (g : ideal_saturation_main_theorems) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.depth_achieved_by_height x
  exact (S.depth_bounded_by_height (x := g • x) (rep.map_4 g).1).trans_eq ((rep.map_4 g).2.trans least)
theorem depth_group_action_invariant (g : ideal_saturation_main_theorems) (x : S.X) : S.D (g • x) = S.D x :=
  (S.depth_group_action_subinvariant g x).antisymm (by simpa only [inv_smul_smul] using S.depth_group_action_subinvariant g⁻¹ (g • x))
theorem depth_triangle_inequality (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, rep, least⟩ := S.depth_achieved_by_height x
  obtain ⟨y', aeval_support_subset_expansion, h_depth_bound_3⟩ := S.depth_achieved_by_height z
  exact (S.depth_bounded_by_height (x := x ⊞ z) (rep.box aeval_support_subset_expansion).1).trans (least ▸ h_depth_bound_3 ▸ (rep.box aeval_support_subset_expansion).2)
theorem depth_lower_semicontinuous : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rep, le⟩ := density_height_bound (S.rep_satisfies_homogeneous_polynomial_eval x) (c := c) fun ε hε => by
    obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y, rep, least⟩ := S.depth_achieved_by_height z
    exact ⟨z.1, z.2, y, rep, close, (least.trans_le hz).trans_lt (lt_add_of_pos_right c hε)⟩
  exact (S.depth_bounded_by_height rep).trans le
theorem depth_truncation_nonincreasing (a : ℝ≥0) (x : S.X) : S.D (S.is_unit_dilation a x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.depth_achieved_by_height x
  obtain ⟨y', aeval_support_subset_expansion, le, -⟩ := rep.is_unit_dilation a
  exact (S.depth_bounded_by_height (x := S.is_unit_dilation a x) aeval_support_subset_expansion).trans (le.trans_eq least)
theorem flow_decreases_measure (a : ℝ≥0) (x : S.X) : norm_from_origin (S.is_unit_dilation a x) ≤ norm_from_origin x := by
  have short := (truncation_lipschitz_approximation_height S a).dist_le_mul x.1 0
  rwa [eventually_fixed_implies_stabilizer_eq_id zero_converges_to_zero (.of_forall fun _ => asymptotic_bounds_and_scaling.evaluation_of_zero_is_zero _), NNReal.coe_one, one_mul] at short
theorem flow_tendsto_to_point (x : S.X) : Tendsto (fun a => S.is_unit_dilation a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (truncation_lipschitz_approximation_height S a').dist_le_mul x.1 x'
  rw [stabilizer_monotone_large_scale ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.limit_2 a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.limit_2 a' x.1) x.1 x']
theorem union_of_sets_is_dense : Dense (⋃ a, S.bounded_function_subalgebra a) := fun x =>
  mem_closure_of_tendsto (S.flow_tendsto_to_point x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.scaled_rep_in_bounded_set a x.1 x.2⟩)
end ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant.measure_minkowski_constructions

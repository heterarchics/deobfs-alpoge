module
public import Proofs.scaled_metric_witness_valuation
import Proofs.step_function_lipschitz_2
import Proofs.asymptotic_big_o_bounds
import Proofs.height_approximation_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space approximation_height
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

theorem height_bound_by_D {x : S.X} {y} (h : S.structure_lt_m y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, fun _ ⟨_, h', hr⟩ => hr ▸ (good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg h'.1).2⟩ ⟨y, h, rfl⟩
theorem D_achieved_by_witness (x : S.X) : ∃ y, S.structure_lt_m y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, hy, le⟩ := height_bound_via_approximation (S.rep_satisfies_relation x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y', hy', rfl⟩, lt⟩ :=
      exists_lt_of_csInf_lt (s := {r | ∃ y, S.structure_lt_m y x.1 ∧ r = S.ht y})
        ⟨_, S.rep x, S.rep_satisfies_relation x, rfl⟩ (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y', hy', by rwa [dist_self], lt⟩
  exact ⟨y, hy, le_antisymm le (S.height_bound_by_D hy)⟩
theorem witness_bounded_by_ceiling {a : ℝ≥0} {x : S.X} (hx : x ∈ S.bounded_on a) :
    ∃ y, S.structure_lt_m y x.1 ∧ S.ht y = S.D x ∧ ∀ i, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, hy, hD⟩ := S.D_achieved_by_witness x
  have range := asymptotic_bounds_and_scaling.ceil_plus_const_big_o_J_pow_one_tenth (fun i => by positivity)
    ((asymptotic_bounds_and_scaling.lam_big_o_J_pow_one_tenth S).const_mul_left (a : ℝ)) 0
  simp only [add_zero] at range
  obtain ⟨y', hy', le, scaled_ker_projection⟩ := existence_of_bounded_height_sequence_approximation_height hy range fun ε hε =>
    ⟨a, x.1, hx, by rwa [dist_self], .of_forall fun _ => le_rfl⟩
  exact ⟨y', hy', le_antisymm (le.trans hD.le) (S.height_bound_by_D hy'), scaled_ker_projection⟩
theorem D_nonneg_witness_weighted_valuation (x : S.X) : 0 ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.D_achieved_by_witness x
  exact hD ▸ (good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg hy.1).2
private theorem D_smul_le (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, hy, hD⟩ := S.D_achieved_by_witness x
  obtain ⟨y', hy', le, -⟩ := structure_lt_m.smul hy t
  exact (S.height_bound_by_D (x := t • x) hy').trans (le.trans_eq (by rw [hD]))
theorem D_smul_eq (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine le_antisymm (S.D_smul_le t x) ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using S.D_nonneg_witness_weighted_valuation (0 • x)
  · have back := S.D_smul_le t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    have tpos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    calc (t : ℝ) * S.D x ≤ t * ((t : ℝ)⁻¹ * S.D (t • x)) := by gcongr
      _ = S.D (t • x) := by rw [← mul_assoc, mul_inv_cancel₀ tpos.ne', one_mul]
private theorem depth_group_smul_le (g : ideal_saturation_main_theorems) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.D_achieved_by_witness x
  obtain ⟨hy', e⟩ := structure_lt_m.map_submodule_by_linear hy g
  exact (S.height_bound_by_D (x := g • x) hy').trans (e.trans hD).le
theorem depth_group_smul_eq (g : ideal_saturation_main_theorems) (x : S.X) : S.D (g • x) = S.D x :=
  le_antisymm (S.depth_group_smul_le g x) (by simpa using S.depth_group_smul_le g⁻¹ (g • x))
theorem D_add_le (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, hy, hD⟩ := S.D_achieved_by_witness x
  obtain ⟨y', hy', hD'⟩ := S.D_achieved_by_witness z
  obtain ⟨h, le⟩ := structure_lt_m.box hy hy'
  exact (S.height_bound_by_D (x := x ⊞ z) h).trans (le.trans_eq (by rw [hD, hD']))
theorem D_lower_semicontinuous : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c =>
    isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, hy, le⟩ := height_bound_via_approximation (S.rep_satisfies_relation x) (c := c) fun ε hε => by
    obtain ⟨x', hx', Z_satisfies_relation⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y', hy', hD⟩ := S.D_achieved_by_witness x'
    exact ⟨x'.1, x'.2, y', hy', Z_satisfies_relation, hD.trans_lt (lt_add_of_le_of_pos hx' hε)⟩
  exact (S.height_bound_by_D hy).trans le
theorem trunc_D_le (a : ℝ≥0) (x : S.X) : S.D (S.is_rat_trunc a x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.D_achieved_by_witness x
  obtain ⟨y', hy', le, -⟩ := structure_lt_m.is_rat_trunc hy a
  exact (S.height_bound_by_D (x := S.is_rat_trunc a x) hy').trans (le.trans hD.le)
theorem truncation_op_monotone (a : ℝ≥0) (x : S.X) : p_adic_norm_formula (S.is_rat_trunc a x) ≤ p_adic_norm_formula x := by
  have fix : S.limit_2 a 0 = 0 :=
    filter_limit_fixed_point (zero_is_approximable_witness_weighted_valuation (S := S)) (.of_forall fun _ => asymptotic_bounds_and_scaling.step_of_zero_is_zero _)
  have short := (truncation_lipschitz_approximation_height S a).dist_le_mul x.1 0
  rw [fix, NNReal.coe_one, one_mul] at short
  exact short
theorem trunc_tendsto (x : S.X) : Tendsto (fun a => S.is_rat_trunc a x) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨x', hx', Z_satisfies_relation⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a + 1, fun a' ha' => ?_⟩
  have short := (truncation_lipschitz_approximation_height S a').dist_le_mul x.1 x'
  rw [monotone_fixed_point_above ha ha', NNReal.coe_one, one_mul] at short
  exact (dist_triangle _ x' _).trans_lt
    ((add_lt_add (short.trans_lt Z_satisfies_relation) (dist_comm x.1 x' ▸ Z_satisfies_relation)).trans_eq (add_halves ε))
theorem union_of_sets_is_dense : Dense (⋃ a, S.bounded_on a) := fun x =>
  mem_closure_of_tendsto (S.trunc_tendsto x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.scaled_action_maps_to_scaled_set a x.1 x.2⟩)
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions

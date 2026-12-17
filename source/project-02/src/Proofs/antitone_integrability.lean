module

public import Proofs.valuation_sub_level_rate
import Proofs.gaussian_truncated_expectation
import Proofs.lattice_integral_bounds
import Proofs.chain_measure_bounds
import Proofs.tree_measure_limits
import Proofs.matrix_span_bounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open lattice_integral_bounds ring_like_structure_on_relation

theorem lattice_integral_bounds.integrable_shifted_step_minus_indicator (d β : ℝ) :
    Integrable fun b => gaussian_tail_probability_entropy_decomposition_determinant d (b - β) - if b < 0 then (1 : ℝ) else 0 := by
  have box : Integrable ((Set.Icc (-|β|) |β|).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have steps : Integrable fun b => (if b - β < 0 then (1 : ℝ) else 0) - if b < 0 then (1 : ℝ) else 0 := by
    refine box.mono' (Measurable.sub
      (Antitone.measurable fun _ _ h => antitone_step_function_lattice_integral_bounds_2 zero_le_one (sub_le_sub_right h β))
      (antitone_step_function_lattice_integral_bounds_2 zero_le_one).measurable).aestronglyMeasurable (.of_forall fun b => ?_)
    have h₁ := le_abs_self β
    have h₂ := neg_abs_le β
    by_cases hb : b ∈ Set.Icc (-|β|) |β|
    · rw [Set.indicator_of_mem hb]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hb]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
      split_ifs <;> simp <;> rcases hb with hb | hb <;> linarith
  simpa only [Pi.add_def, sub_add_sub_cancel] using ((minus_step_integrable d).comp_sub_right β).add steps

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {Q : path_2 N → Prop} {f : functional_on_states_type N}

namespace valuation_data_entropy_decomposition_determinant_2
variable (R : valuation_data_entropy_decomposition_determinant_2 Q f) (hQ : closed_property Q) (hf : entropy_admissibility Q f) (hp : additive_on_segments Q f)
  {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : zeta_function_structure N ρ κ} (hs : s.good_hypotheses Q)
include hQ hf hp hs

theorem in_range (b : ℝ) : R.scaled_y0_plus_theta s b ∈ R.T.C ρ := matrix_sub_cone_member_in_cone _ fun i => (R.transform_holds hQ hf hp (hs.1 i) _).1.1

theorem bounded_by_o_pow_tangent_valuation_rate_functionals (b : ℝ) : R.scaled_y0_plus_theta s b ≤ R.T.o.pow ρ := bounded_by_pow_lattice_integral_bounds fun i => (R.transform_holds hQ hf hp (hs.1 i) _).1

theorem antitone_of_weighted_step_bound : Antitone (R.scaled_y0_plus_theta s) := fun _ _ h =>
  symmetric_excess_distance.matrix_span_monotone _ fun i => R.rate_antitone hQ hf hp (hs.1 i) (sub_le_sub_right h _)

theorem scaling_identity_tangent_valuation_rate_functionals {ξ : ℝ} (hξ : 0 < ξ) (b : ℝ) : R.scaled_y0_plus_theta (s.loc_scale ξ) b = R.scaled_y0_plus_theta s (b / ξ) := by
  refine congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.span_closed s.v) (funext fun i => ?_)
  rw [← R.rate_scaling_invariance hQ hf hp (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']
  rfl

theorem integrable_sandwiched_function {g : ℝ → ℝ} (anti : Antitone g) {φ : ℝ} (hφ : 0 < φ)
    (low : ∀ b, R.T.cross_rel (R.scaled_y0_plus_theta s b) φ / φ ≤ g b) (high : ∀ b, g b ≤ R.T.rank_in_subset (R.T.saturation_2 (R.scaled_y0_plus_theta s b))) :
    Integrable fun b => g b - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
  choose c hc using hs.2
  have pure := fun i b => (R.transform_holds hQ hf hp (hs.1 i) b).1
  have rk := fun i b => (R.transform_holds hQ hf hp (hs.1 i) b).2
  refine integrable_of_le_of_le
    (anti.measurable.sub (antitone_step_function_lattice_integral_bounds_2 (Nat.cast_nonneg _)).measurable).aestronglyMeasurable
    (.of_forall fun b => ?_) (.of_forall fun b => ?_)
    (integrable_finsetSum Finset.univ fun j _ => integrable_shifted_step_minus_indicator (s.x (c j)).norm (s.β (c j)))
    (integrable_finsetSum Finset.univ fun i _ => (integrable_shifted_step_minus_indicator (s.x i).norm (s.β i)).abs)
  · have h := (sum_bound_via_scaled_measure (fun i => pure i (b - s.β i)) hc hφ).trans (low b)
    simp only [rk] at h
    simp only [Finset.sum_sub_distrib]
    refine sub_le_sub h (le_of_eq ?_)
    split_ifs <;> simp
  · by_cases hb : b < 0
    · simp only [hb, ite_true]
      exact (sub_nonpos.2 ((high b).trans (measure_le_cardinality (projection_properties_shift_lift_convexity (R.in_range hQ hf hp hs b)
        (R.bounded_by_o_pow_tangent_valuation_rate_functionals hQ hf hp hs b)).1.2.1))).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · simp only [hb, ite_false, sub_zero]
      exact (high b).trans ((measure_sum_inequality fun i => pure i (b - s.β i)).trans
        (Finset.sum_le_sum fun i _ => (rk i _).le.trans (le_abs_self _)))

theorem of_antitone : Antitone fun b => R.T.saturation_2 (R.scaled_y0_plus_theta s b) := fun x y h =>
  monotone_on_chain (R.in_range hQ hf hp hs y) (R.in_range hQ hf hp hs x) (R.bounded_by_o_pow_tangent_valuation_rate_functionals hQ hf hp hs x)
    (R.antitone_of_weighted_step_bound hQ hf hp hs h)

theorem integrable_minus_indicator :
    Integrable fun b => R.T.rank_in_subset (R.T.saturation_2 (R.scaled_y0_plus_theta s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_sandwiched_function hQ hf hp hs
    (fun x _ h => scaled_increment_density.monotone_in_subset (projection_properties_shift_lift_convexity (R.in_range hQ hf hp hs x) (R.bounded_by_o_pow_tangent_valuation_rate_functionals hQ hf hp hs x)).1.2.1
      (R.of_antitone hQ hf hp hs h) zero_le_one) one_pos
    (fun b => scaled_measure_bound (R.in_range hQ hf hp hs b) (R.bounded_by_o_pow_tangent_valuation_rate_functionals hQ hf hp hs b) one_pos) fun _ => le_rfl

theorem integrable_div_phi_minus_indicator {φ : ℝ} (hφ : 0 < φ) :
    Integrable fun b => R.T.cross_rel (R.scaled_y0_plus_theta s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0 :=
  R.integrable_sandwiched_function hQ hf hp hs
    (fun x _ h => div_le_div_of_nonneg_right
      (scaled_increment_density.monotone_in_subset (R.bounded_by_o_pow_tangent_valuation_rate_functionals hQ hf hp hs x) (R.antitone_of_weighted_step_bound hQ hf hp hs h) hφ.le) hφ.le) hφ
    (fun _ => le_rfl) fun b => scaled_measure_bound (R.in_range hQ hf hp hs b) (R.bounded_by_o_pow_tangent_valuation_rate_functionals hQ hf hp hs b) hφ

omit hQ hf hp in
private theorem sub_convex_combo_in_ball : matroid_structure_entropy_decomposition_determinant_2.Sub.span_closed s.v (fun i => R.T.power_2 (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ :=
  R.T.tonorm_structure_entropy_decomposition_determinant.span_target_in_B (integer_matrix_condition_implies hs.2) fun i => eval_of_le_member_in_le _ (R.unit_in_M (hs.1 i))

theorem integral_lower_bound_for_f {φ : ℝ} (hφ : 0 < φ) :
    (∫ b, (R.T.cross_rel (R.scaled_y0_plus_theta s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) - Fintype.card ρ * φ ≤ f s := by
  rw [← R.value s hs]
  refine lattice_integral_inequality (R.sub_convex_combo_in_ball hs) (R.in_range hQ hf hp hs) (R.bounded_by_o_pow_tangent_valuation_rate_functionals hQ hf hp hs)
    (R.antitone_of_weighted_step_bound hQ hf hp hs) (fun b => ?_) hφ (R.integrable_div_phi_minus_indicator hQ hf hp hs hφ)
  have mem := fun i b => (R.transform_holds hQ hf hp (hs.1 i) b).1.1
  rw [scaled_y0_plus_theta, eval_commutes_with_matrix_sub _ _ fun i => mem i _]
  refine symmetric_excess_distance.matrix_span_monotone _ fun i => ?_
  rw [show -b = -s.β i + -(b - s.β i) by ring, power_additive_equiv _ _ (mem i _)]
  exact (shift_le_iff _ (R.T.power_in_span_2 _ _ (mem i _)) (R.mem _ (hs.1 i))).2 ((R.rate_range_dense_in_dual hQ hf hp (hs.1 i)).2.1 _ ⟨_, rfl⟩)

theorem integral_upper_bound_for_f :
    f s ≤ ∫ b, (R.T.rank_in_subset (R.T.saturation_2 (R.scaled_y0_plus_theta s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have sat := fun b => projection_properties_shift_lift_convexity (R.in_range hQ hf hp hs b) (R.bounded_by_o_pow_tangent_valuation_rate_functionals hQ hf hp hs b)
  have mem := fun i b => (R.transform_holds hQ hf hp (hs.1 i) b).1.1
  obtain ⟨n, hn, sup, atom_2⟩ := exists_lub_full_integral (fun b => (sat b).1) (R.of_antitone hQ hf hp hs)
    (R.integrable_minus_indicator hQ hf hp hs)
  rw [← R.value s hs, ← atom_2]
  refine scaled_increment_density.measure_monotone_on_subtrees hn (R.sub_convex_combo_in_ball hs) (Finset.sup_le fun i _ => ?_)
  have hU := R.mem _ (hs.1 i)
  have hn' := R.T.power_in_span_2 (s.β i) n sup.1
  have le : (R.U (s.x i)).mod_index (fun j => s.v j i) ≤ R.T.power_2 (s.β i) n := by
    refine pointwise_bound_implies_global (mem i) (R.rate_range_dense_in_dual hQ hf hp (hs.1 i)) _ hn' fun b => ?_
    have col : (R.upper_set (s.x i) b).mod_index (fun j => s.v j i) ≤ R.T.saturation_2 (R.scaled_y0_plus_theta s (b + s.β i)) := by
      refine le_trans ?_ (sat _).2.1
      simpa only [add_sub_cancel_right, scaled_y0_plus_theta] using
        symmetric_excess_distance.column_span_le_sup s.v (fun i' => R.upper_set (s.x i') (b + s.β i - s.β i')) i
    refine ((shift_le_iff _ (R.T.map_preserves _ _ (mem i b)) (sat _).1.1).2 col).trans ?_
    rw [show -b = s.β i + -(b + s.β i) by ring, power_additive_equiv _ _ (sat _).1.1]
    exact (shift_le_iff _ (R.T.power_in_span_2 _ _ (sat _).1.1) sup.1).2 (sup.2.1 _ ⟨_, rfl⟩)
  have shifted_polynomial_map := (shift_le_iff (-s.β i) (R.T.map_preserves _ _ hU) hn').2 le
  rw [← power_additive_equiv _ _ sup.1, neg_add_cancel, shift_zero_eq_id_shift_lift_convexity sup.1] at shifted_polynomial_map
  exact (transform_commutes_with _ _ hU).ge.trans shifted_polynomial_map
end valuation_data_entropy_decomposition_determinant_2

end entropy_decomposition_determinant

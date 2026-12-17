module

public import Proofs.lattice_eval_norm_properties
import Proofs.step_function_copair_integral
import Proofs.measure_call_determination

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adjoin_derivation_lift_2
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L] {n n' x y : step_function_structure_entropy_decomposition_determinant L}

theorem inf_via_min_on_coupling (x y : step_function_structure_entropy_decomposition_determinant L) : (x ⊓ y).C_measure_equals = (joint_step_measure x y).map fun p => min p.1 p.2 :=
  unique_by_step _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, inf_step_distrib, ← pair_measure_quadrant_formula]
    congr 1
    ext p
    simp [Prod.le_def]

theorem integral_max_shift_formula (x y : step_function_structure_entropy_decomposition_determinant L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂joint_step_measure x y = y.step_mean - (x.is_unit_translation r ⊓ y).step_mean := by
  have int : Integrable (fun p : ℝ × ℝ => min (p.1 + r) p.2) (joint_step_measure x y) :=
    ((pair_fst_integrable x y).add (integrable_const r)).inf (pair_snd_integrable x y)
  rw [y_mean_via_measure x y, step_mean, inf_via_min_on_coupling, integral_map (by fun_prop) (by fun_prop), shift_measure_translation,
    integral_map (by fun_prop) (by fun_prop), ← integral_sub (pair_snd_integrable x y) int]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem measure_of_shifted_meet (h : is_orthogonal_pair n n') (hx : is_fixed_by_group_element n n' x) (hy : is_fixed_by_group_element n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).step_mean = (x ⊓ y).step_mean + n.step_mean := by
  refine le_antisymm ?_ ?_
  · have le : (x ⊞₂ n) ⊓ (y ⊞₂ n) ⊞₂ n' ≤ x ⊓ y :=
      le_inf ((join_monotone inf_le_left le_rfl).trans_eq (h.add_right_inv hx))
        ((join_monotone inf_le_right le_rfl).trans_eq (h.add_right_inv hy))
    have := average_monotone le
    rw [sup_additivity_of_v, h.step_mean] at this
    linarith
  · rw [← sup_additivity_of_v]
    exact average_monotone (le_inf (join_monotone inf_le_left le_rfl) (join_monotone inf_le_right le_rfl))

theorem shift_preserves_condition_submodule_projection_idempotent (hx : is_fixed_by_group_element n n' x) (r : ℝ) : is_fixed_by_group_element n n' (x.is_unit_translation r) := fun a => hx (a - r)

theorem difference_map_invariant_under_shift (h : is_orthogonal_pair n n') (hx : is_fixed_by_group_element n n' x) (hy : is_fixed_by_group_element n n' y) :
    ((joint_step_measure (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (joint_step_measure x y).map fun q => q.1 - q.2 := by
  have int : ∀ u v : step_function_structure_entropy_decomposition_determinant L, Integrable (fun t => t) ((joint_step_measure u v).map fun q => q.1 - q.2) := fun u v =>
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((pair_fst_integrable u v).sub (pair_snd_integrable u v))
  have cut : ∀ (u v : step_function_structure_entropy_decomposition_determinant L) (r : ℝ), ∫ t, max (t - r) 0 ∂((joint_step_measure u v).map fun q => q.1 - q.2) =
      u.step_mean - (v.is_unit_translation r ⊓ u).step_mean := fun u v r => by
    rw [← integral_max_shift_formula, pair_measure_swap v u, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    rfl
  refine call_option_measure_moments.measure_determined_by_call_function (int _ _) (int _ _) fun r => ?_
  rw [cut, cut, ← shift_join_commute, measure_of_shifted_meet h (shift_preserves_condition_submodule_projection_idempotent hy r) hx, sup_additivity_of_v]
  ring

end entropy_decomposition_determinant.probabilistic_independence_bounds.adjoin_derivation_lift_2

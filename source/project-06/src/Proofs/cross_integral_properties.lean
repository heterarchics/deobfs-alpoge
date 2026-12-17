module

public import Proofs.product_measure_step_formula
public import Proofs.mixed_step_filtration_lattice
public import Proofs.lattice_val_pair_ineq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals
variable {L : Type*} [valued_complete_lattice L]

def weighted_cross_integral (x y : step_function_structure_entropy_decomposition_determinant L) : ℝ := ∫ p, p.1 * p.2 ∂joint_step_measure x y

private theorem pair_fst_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1) (joint_step_measure x y) :=
  (fst_memLp2_coupling x y).integrable one_le_two

private theorem linear_gaussian_integrable (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (joint_step_measure x y) :=
  (fst_memLp2_coupling x y).integrable_mul (snd_memLp2_coupling x y)

theorem cross_integral_upper_set (z x : step_function_structure_entropy_decomposition_determinant L) {U : Set ℝ} (hU : IsUpperSet U) :
    weighted_cross_integral z (is_unit_of_is_unit_submodule (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂joint_step_measure z x := by
  have law := pair_map_composition _ _ identity_satisfies_property_ultrafilter_limit_structure_3 (upper_set_indicator_monotone hU) z x
  rw [comp_id_eq_self_orthogonal_pair_lattice_steps] at law
  have lp_element_measurable : Measurable fun p : ℝ × ℝ => (id p.1, U.indicator (1 : ℝ → ℝ) p.2) :=
    measurable_fst.prodMk ((upper_set_indicator_monotone hU).mono.measurable.comp measurable_snd)
  rw [weighted_cross_integral, sup_step_eq_comp_upper_set x hU, law, integral_map lp_element_measurable.aemeasurable (by fun_prop)]
  rfl

theorem cross_integral_step (z x : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    weighted_cross_integral z (is_unit_of_is_unit_submodule (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂joint_step_measure z x := by
  rw [← step_sup_from_icI, cross_integral_upper_set z x (isUpperSet_Ici a)]
  simp only [indicator_apply, mem_Ici, Pi.one_apply]

theorem cross_integral_top (z x : step_function_structure_entropy_decomposition_determinant L) : weighted_cross_integral z (is_unit_of_is_unit_submodule ⊤) = ∫ p, p.1 ∂joint_step_measure z x := by
  simpa [x.top] using cross_integral_upper_set z x isUpperSet_univ

theorem cross_integral_equals_lebesgue_integral (z x : step_function_structure_entropy_decomposition_determinant L) : weighted_cross_integral z x = degree_integral_orthogonal_pair_lattice_steps (fun S => weighted_cross_integral z (is_unit_of_is_unit_submodule S)) x := by
  simp only [degree_integral_orthogonal_pair_lattice_steps, cross_integral_step, cross_integral_top z x]
  rw [integral_split_at_zero (step_difference_integrable_orthogonal_pair_lattice_steps_2 measurable_snd measurable_fst (pair_fst_integrable z x) (linear_gaussian_integrable z x)),
    conditional_integral_equals_product measurable_snd measurable_fst (pair_fst_integrable z x) (linear_gaussian_integrable z x), weighted_cross_integral]

private theorem step_cross_integral_subtraction (z : step_function_structure_entropy_decomposition_determinant L) (S : L) (a : ℝ) :
    ((∫ p, (if 1 ≤ p.2 then 1 else 0) * (if a ≤ p.1 then 1 else 0) ∂joint_step_measure z (is_unit_of_is_unit_submodule S)) -
      if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then 1 else 0) ∂joint_step_measure z (is_unit_of_is_unit_submodule S) else 0) =
    val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
  have one : (is_unit_of_is_unit_submodule S).step 1 = S := scaling_step_eq_self_unit S one_pos le_rfl
  congr 1
  · rw [← one, ← pair_measure_quadrant_formula, one, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : a ≤ p.1 <;> by_cases h' : 1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
  · congr 1
    rw [← one, ← coupling_real_univ_prod_icI_eq_val_step z, one, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h' : 1 ≤ p.2 <;> simp [indicator, h']

theorem cross_integral_as_integral_of_step_diff (z : step_function_structure_entropy_decomposition_determinant L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      weighted_cross_integral z (is_unit_of_is_unit_submodule S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have lp_element_measurable : Measurable fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have int : Integrable (fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0) (joint_step_measure z (is_unit_of_is_unit_submodule S)) :=
    (integrable_const (1 : ℝ)).indicator hs
  have pair_snd_has_int_bound : Integrable (fun p : ℝ × ℝ => (if 1 ≤ p.2 then (1 : ℝ) else 0) * p.1) (joint_step_measure z (is_unit_of_is_unit_submodule S)) :=
    ((pair_fst_integrable z (is_unit_of_is_unit_submodule S)).indicator hs).congr (.of_forall fun p => by simp [indicator])
  simp only [← step_cross_integral_subtraction]
  refine ⟨step_difference_integrable_orthogonal_pair_lattice_steps_2 measurable_fst lp_element_measurable int pair_snd_has_int_bound, ?_⟩
  rw [conditional_integral_equals_product measurable_fst lp_element_measurable int pair_snd_has_int_bound]
  simpa only [scaling_step_eq_self_unit S one_pos le_rfl, mul_comm] using cross_integral_step z (is_unit_of_is_unit_submodule S) 1

theorem cross_integral_bot_zero (z : step_function_structure_entropy_decomposition_determinant L) : weighted_cross_integral z (is_unit_of_is_unit_submodule ⊥) = 0 := by
  simp [(cross_integral_as_integral_of_step_diff z ⊥).2, valued_complete_lattice.val_bot]

theorem cross_integral_modular_inequality (z : step_function_structure_entropy_decomposition_determinant L) (S T : L) :
    weighted_cross_integral z (is_unit_of_is_unit_submodule S) + weighted_cross_integral z (is_unit_of_is_unit_submodule T) ≤ weighted_cross_integral z (is_unit_of_is_unit_submodule (S ⊔ T)) + weighted_cross_integral z (is_unit_of_is_unit_submodule (S ⊓ T)) := by
  simp only [(cross_integral_as_integral_of_step_diff z _).2]
  rw [← integral_add (cross_integral_as_integral_of_step_diff z _).1 (cross_integral_as_integral_of_step_diff z _).1,
    ← integral_add (cross_integral_as_integral_of_step_diff z _).1 (cross_integral_as_integral_of_step_diff z _).1]
  refine integral_mono ((cross_integral_as_integral_of_step_diff z _).1.add (cross_integral_as_integral_of_step_diff z _).1)
    ((cross_integral_as_integral_of_step_diff z _).1.add (cross_integral_as_integral_of_step_diff z _).1) fun a => ?_
  have h₁ := valued_lattice.val_meet_sum_ineq (z.step a) S T
  have h₂ := valued_lattice.val_add_lattice S T
  dsimp only
  split_ifs <;> linarith

theorem cross_integral_subadditive (z : step_function_structure_entropy_decomposition_determinant L) {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    weighted_cross_integral z x + weighted_cross_integral z y ≤ weighted_cross_integral z (eval_finset_sum_valuation_height_bounds_5 x y) := by
  rw [cross_integral_equals_lebesgue_integral z x, cross_integral_equals_lebesgue_integral z y, cross_integral_equals_lebesgue_integral z (eval_finset_sum_valuation_height_bounds_5 x y)]
  exact degree_subadditivity_sum _ ⊤ (cross_integral_bot_zero z) (fun S _ T _ => cross_integral_modular_inequality z S T) hx hy (fun _ => trivial)
    fun _ => trivial

end entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_convolution_cross_integrals

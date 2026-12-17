import Statements.SzpiroConjecture
import Proofs.weierstrass_height_bounds_4
import Proofs.septic_bound_parameters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem tower_eq_ref.szpiro_ab_tower_equality : @SzpiroConjecture.AbcStatement.tower = @_root_.diophantine_approximation_height_bounds.sub_fin_succ := rfl

theorem tower_eq_ref.szpiro_corollaries_definitions_match :
    @SzpiroConjecture.Corollaries.DivAt = @_root_.valuation_height_bounds_4.valuation_le_exp_neg_n ∧
    @SzpiroConjecture.Corollaries.IntegralAt = @_root_.valuation_height_bounds_4.minimal_at_v ∧
    @SzpiroConjecture.Corollaries.IsModelAt = @_root_.valuation_height_bounds_4.minimal_model_at_v_valuation_height_bounds_5 ∧
    @SzpiroConjecture.Corollaries.minDiscOrd = @_root_.valuation_height_bounds_4.reduction_level ∧
    @SzpiroConjecture.Corollaries.condExp = @_root_.valuation_height_bounds_4.kodaira_type_indicator ∧
    @SzpiroConjecture.Corollaries.logMinDisc = @_root_.valuation_height_bounds_4.naive_height ∧
    @SzpiroConjecture.Corollaries.logTameCond = @_root_.valuation_height_bounds_4.conductor_height_valuation_height_bounds_5 ∧
    @SzpiroConjecture.Corollaries.szpiroIndex = @_root_.valuation_height_bounds_4.linear_formula_36m40 ∧
    @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.valuation_height_bounds_4.helper_C_seven_times_plus_seventy_two :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tower_eq_ref.szpiro_sharp_constant_equality : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant = @_root_.bounded_height_framework.solution_encoding_type.helper_fn_d_n_alt := by
  funext d n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant _root_.bounded_height_framework.solution_encoding_type.helper_fn_d_n_alt
  rw [tower_eq_ref.szpiro_ab_tower_equality]

theorem tower_eq_ref.p_map_decomposition : @SzpiroConjecture.Corollaries.SzpiroFieldSharpWith = @_root_.valuation_height_bounds_4.faltings_height_bound_C := rfl

theorem tower_eq_ref.szpiro_field_sharp_const_equality : @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.valuation_height_bounds_4.helper_C_seven_times_plus_seventy_two := rfl

theorem tower_eq_ref.T_r_determine_point :
    SzpiroConjecture.OverField = (type_of% (@bounded_height_framework.recursive_bound_theorems.weierstrass_height_bounds.conjunction_two_height_bounds_on_element_C).1) ∧
    SzpiroConjecture.ConstantComputable = (type_of% @bounded_height_framework.recursive_bound_theorems.computable_bound_functions.computable_fn_composition) := by
  unfold SzpiroConjecture.OverField SzpiroConjecture.ConstantComputable
  rw [tower_eq_ref.szpiro_sharp_constant_equality, tower_eq_ref.p_map_decomposition, tower_eq_ref.szpiro_field_sharp_const_equality]
  exact ⟨rfl, rfl⟩

theorem tower_eq_ref.with_forms_holds : SzpiroConjecture.OverField ∧ SzpiroConjecture.ConstantComputable :=
  ⟨tower_eq_ref.T_r_determine_point.1.mpr (@bounded_height_framework.recursive_bound_theorems.weierstrass_height_bounds.conjunction_two_height_bounds_on_element_C).1,
    tower_eq_ref.T_r_determine_point.2.mpr @bounded_height_framework.recursive_bound_theorems.computable_bound_functions.computable_fn_composition⟩

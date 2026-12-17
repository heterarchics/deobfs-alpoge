import Statements.AbcInequalityRelative
import Proofs.height_bound_conjecture_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_statement_field_equalities

theorem absolute_log_height_definitional_equality : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @_root_.diophantine_approximation_height_bounds.ht := rfl
theorem logarithmic_radical_statement_eq : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @_root_.diophantine_approximation_height_bounds.normalized_varying_places_height := rfl
theorem all_fields_at_statement_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt = @_root_.bounded_height_framework.Flat.flat_height_bound := rfl
theorem slope_two_with_statement_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoWith = @_root_.bounded_height_framework.Flat.flat_symmetric_bound := rfl
theorem slope_one_with_statement_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneWith = @_root_.bounded_height_framework.Flat.flat_general_bound := rfl
theorem slope_two_explicit_statement_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoExplicit = @_root_.bounded_height_framework.Flat.flat_complexity_bound := rfl
theorem slope_one_explicit_statement_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit = @_root_.bounded_height_framework.Flat.flat_tower_bound := rfl

theorem T_r_determine_point : AbcInequalityRelative.AllDegrees = (_root_.bounded_height_framework.Flat.flat_complexity_bound ∧ _root_.bounded_height_framework.Flat.flat_tower_bound) := rfl

theorem t_maps_to_aeval : AbcInequalityRelative.AllDegrees := Eq.mpr T_r_determine_point (⟨_root_.bounded_height_framework.Flat.flat_property_c_holds, _root_.bounded_height_framework.Flat.flat_tower_bound_existence⟩ : _root_.bounded_height_framework.Flat.flat_complexity_bound ∧ _root_.bounded_height_framework.Flat.flat_tower_bound)

end abc_statement_field_equalities

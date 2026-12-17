import Statements.AbcInequalityFields
import Proofs.number_field_height_discriminant
import Proofs.diophantine_tower_bounds
import Proofs.explicit_height_constants
import Proofs.tower_growth_bound

set_option smartUnfolding false in
theorem effective_faltings_proof.definitions_equivalence :
    @AbcInequalityFields.AbcStatement.absoluteLogHeight = @_root_.diophantine_approximation_height_bounds.ht ∧
    @AbcInequalityFields.AbcStatement.logarithmicRadical = @_root_.diophantine_approximation_height_bounds.normalized_varying_places_height ∧
    @AbcInequalityFields.AbcStatement.tower = @_root_.diophantine_approximation_height_bounds.dense_subring_structure_construction ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAt = @_root_.diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees = @_root_.diophantine_approximation_height_bounds.tower_exponential_height_bound ∧
    @AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree = @_root_.bounded_height_framework.witt_vector_valuation_filtration.diophantine_approximation_bound_witt_vector_valuation_filtration_3_2 ∧
    @AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree = @_root_.bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent.height_bound_conjecture_height_bound_conjectures_4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem effective_faltings_proof.T_r_determine_point :
    AbcInequalityFields.Statement = ((type_of% (bounded_height_framework.field_jacobian_criterion_main.tower_growth_bound_from_height_bound bounded_height_framework.field_jacobian_criterion_main.standalone_height_bound_explicit_constants)) ∧
      (type_of% bounded_height_framework.witt_vector_valuation_filtration.diophantine_approximation_bound_witt_vector_valuation_filtration_3_4) ∧
      (type_of% bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent.height_bound_via_discriminant)) :=
  rfl

theorem effective_faltings_proof.relative_form_holds : AbcInequalityFields.Statement :=
  ⟨(bounded_height_framework.field_jacobian_criterion_main.tower_growth_bound_from_height_bound bounded_height_framework.field_jacobian_criterion_main.standalone_height_bound_explicit_constants),
    bounded_height_framework.witt_vector_valuation_filtration.diophantine_approximation_bound_witt_vector_valuation_filtration_3_4,
    bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent.height_bound_via_discriminant⟩

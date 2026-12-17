import Statements.SkolemProblem
import Proofs.computable_bound_lattice
import Proofs.primrec_nat_arithmetic
import Proofs.bounded_solution_composition
import Proofs.computable_nonnegativity
import Proofs.iterated_doubling_growth

set_option smartUnfolding false in
theorem smooth_curve_field_corr.definitions_match_reference :
    @SkolemProblem.AbcStatement.tower = @_root_.diophantine_approximation_height_bounds.sub_fin_succ ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recStep = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.linear_recurrence_step_height_and_lattice_definitions_2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeq = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.iterate_recurrence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.bounded_hitting_time ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeqList = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.list_recurrence_height_and_lattice_definitions ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.list_recurrence_zero_decidable_height_and_lattice_definitions_2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.recurrence_zero_set_characterization_height_and_lattice_definitions_2 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.satisfies_linear_recurrence ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.characteristic_polynomial_height_and_lattice_definitions ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleRecurrence = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.bounded_recurrence_conditions ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.torsionBound = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.power_2d_d_plus_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.ZerosPeriodicFrom = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.periodic_zero_pattern ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.double_factorial_bound_height_and_lattice_definitions ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.bounded_solution_existence_height_and_lattice_definitions ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.auxiliary_parameter_T ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.eventual_nonnegativity_property ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.finite_nonnegativity_property ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.iterate_step_height_and_lattice_definitions ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.iterate_head_value ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.valid_polynomial_input ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.iterated_doubling_bound :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem smooth_curve_field_corr.T_r_determine_point :
    SkolemProblem.Statement = ((type_of% @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.list_recurrence_zero_decidable_height_and_lattice_definitions_3) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.recurrence_zero_set_characterization_height_and_lattice_definitions_3) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.bounded_hitting_time_holds_for_auxiliary_T) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.computable_sub_height_and_lattice_definitions) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.exists_computable_nonnegativity_checker) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.bounded_solution_existence_composition) ∧
      (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.is_fast_growing_and_regularity)) :=
  rfl

theorem smooth_curve_field_corr.t_maps_to_aeval : SkolemProblem.Statement :=
  ⟨@bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.list_recurrence_zero_decidable_height_and_lattice_definitions_3,
    @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.recurrence_zero_set_characterization_height_and_lattice_definitions_3,
    @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.bounded_hitting_time_holds_for_auxiliary_T,
    @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.computable_sub_height_and_lattice_definitions,
    @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.exists_computable_nonnegativity_checker,
    @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.bounded_solution_existence_composition,
    @bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions.is_fast_growing_and_regularity⟩

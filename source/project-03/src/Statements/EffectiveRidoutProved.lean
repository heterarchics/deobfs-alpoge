import Statements.EffectiveRidout
import Proofs.tower_bound_approximation

theorem smooth_curve_correspondence.definitions_match_reference :
    @EffectiveRidout.Arithmetic.Roth.coefficientNorm = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.complexification_and_tensor_lift ∧
    @EffectiveRidout.Arithmetic.Roth.logSum = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.sum_logs_of_set ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutBound = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.irrational_root_approximation_bound ∧
    @EffectiveRidout.Arithmetic.Roth.RidoutWith = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.computable_irrationality_measure ∧
    @EffectiveRidout.Arithmetic.Roth.ridoutExplicit = @_root_.bounded_height_framework.diophantine_approximation_bounds_2.tower_bound_explicit_diophantine_approximation_bounds_3 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem smooth_curve_correspondence.T_r_determine_point :
    EffectiveRidout.Statement = (type_of% @bounded_height_framework.diophantine_approximation_bounds_2.tower_bound_satisfies_property_diophantine_approximation_bounds_3) :=
  rfl

theorem smooth_curve_correspondence.t_maps_to_aeval : EffectiveRidout.Statement :=
  @bounded_height_framework.diophantine_approximation_bounds_2.tower_bound_satisfies_property_diophantine_approximation_bounds_3

import Statements.MordellPlaneCurves
import Proofs.bivariate_root_counting

theorem smooth_curve_theorem.all_definitions_match_external :
    @MordellPlaneCurves.AbcStatement.absoluteLogHeight = @_root_.diophantine_approximation_height_bounds.ht ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.bounded_height_framework.height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Place = @_root_.bounded_height_framework.height_bound_transcendence.theory_with_continuous_lub ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Genus = @_root_.bounded_height_framework.height_bound_transcendence.integral_covering_and_lifting ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight = @_root_.bounded_height_framework.height_bound_transcendence.good_polynomial_height_bound_transcendence :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem smooth_curve_theorem.T_r_determine_point :
    MordellPlaneCurves.Statement = (type_of% @multivariate_polynomial_homogeneous.counting_degree_bounds.height_bound_bivariate_root_counting_degree_bounds) :=
  rfl

theorem smooth_curve_theorem.abc_inequality_proved : MordellPlaneCurves.Statement :=
  @multivariate_polynomial_homogeneous.counting_degree_bounds.height_bound_bivariate_root_counting_degree_bounds

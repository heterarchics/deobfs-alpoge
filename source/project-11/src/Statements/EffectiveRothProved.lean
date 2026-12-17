import Statements.EffectiveRoth
import Proofs.liouville_irrationality_bound

theorem smooth_curve_field.all_definitions_match_external :
    @EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold = @_root_.multivariate_polynomial_homogeneous.liouville_witt_cardinality.liouville_bound_exponent :=
  rfl

theorem smooth_curve_field.T_r_determine_point :
    EffectiveRoth.Statement = (type_of% @multivariate_polynomial_homogeneous.liouville_witt_cardinality.liouville_irrationality_measure) :=
  rfl

theorem smooth_curve_field.abc_inequality_proved : EffectiveRoth.Statement :=
  @multivariate_polynomial_homogeneous.liouville_witt_cardinality.liouville_irrationality_measure

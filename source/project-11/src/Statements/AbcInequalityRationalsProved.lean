import Statements.AbcInequalityRationals
import Proofs.abc_inequality_coprime

set_option smartUnfolding false in
theorem smooth_curve_corr.all_definitions_match_external :
    @AbcInequalityRationals.AbcStatement.naturalRadical = @_root_.diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds ∧
    @AbcInequalityRationals.AbcStatement.NaturalInequalityAt = @_root_.diophantine_approximation_height_bounds.abc_inequality ∧
    @AbcInequalityRationals.AbcStatement.tower = @_root_.diophantine_approximation_height_bounds.sub_fin_succ ∧
    @AbcInequalityRationals.AbcStatement.AbcInequality = @_root_.diophantine_approximation_height_bounds.forall_n_condition :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem smooth_curve_corr.T_r_determine_point :
    AbcInequalityRationals.Statement = (type_of% bounded_height_framework.forall_n_abc_inequality_holds) :=
  rfl

theorem smooth_curve_corr.abc_inequality_proved : AbcInequalityRationals.Statement :=
  bounded_height_framework.forall_n_abc_inequality_holds

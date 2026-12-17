import Statements.FueterPolyaExplicit
import Proofs.injective_power_sums

theorem smooth_curve_corr.definitions_match_reference :
    @FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom = @_root_.bounded_height_framework.valid_construction.bivariate_transcendence_valuation.injective_power_sum_property :=
  rfl

theorem smooth_curve_corr.T_r_determine_point : FueterPolyaExplicit.Statement = (type_of% @bounded_height_framework.valid_construction.bivariate_transcendence_valuation.injective_property_at_421) :=
  congrFun smooth_curve_corr.definitions_match_reference 421

theorem smooth_curve_corr.t_maps_to_aeval : FueterPolyaExplicit.Statement :=
  smooth_curve_corr.T_r_determine_point.mpr bounded_height_framework.valid_construction.bivariate_transcendence_valuation.injective_property_at_421

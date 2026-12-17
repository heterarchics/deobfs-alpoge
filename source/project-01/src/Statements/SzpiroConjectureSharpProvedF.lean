import Statements.SzpiroConjectureSharp
import Proofs.tower_growth_bound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem smooth_curve_correspondence.hypersurfaces_identification :
    @SzpiroConjectureSharp.AbcStatement.absoluteLogHeight = @_root_.diophantine_approximation_height_bounds.ht ∧
    @SzpiroConjectureSharp.Corollaries.DivAt = @_root_.valuation_height_bounds_3.valuation_le_exp_neg_n ∧
    @SzpiroConjectureSharp.Corollaries.IntegralAt = @_root_.valuation_height_bounds_3.minimal_at_v ∧
    @SzpiroConjectureSharp.Corollaries.IsModelAt = @_root_.valuation_height_bounds_3.minimal_model_at_v_valuation_height_bounds_5 ∧
    @SzpiroConjectureSharp.Corollaries.minDiscOrd = @_root_.valuation_height_bounds_3.reduction_level ∧
    @SzpiroConjectureSharp.Corollaries.condExp = @_root_.valuation_height_bounds_3.reduction_type_at_v ∧
    @SzpiroConjectureSharp.Corollaries.logMinDisc = @_root_.valuation_height_bounds_3.naive_height ∧
    @SzpiroConjectureSharp.Corollaries.logTameCond = @_root_.valuation_height_bounds_3.conductor_height_valuation_height_bounds_5 ∧
    @SzpiroConjectureSharp.Corollaries.jInv = @_root_.valuation_height_bounds_3.j_invariant_variant ∧
    @SzpiroConjectureSharp.Corollaries.naiveCurveHeight = @_root_.valuation_height_bounds_3.faltings_height_valuation_height_bounds_5_3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem smooth_curve_correspondence.szpiro_field_sharp_with_identification : @SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith = @_root_.valuation_height_bounds_3.faltings_height_bound_C := rfl

theorem smooth_curve_correspondence.j_invariant_height_field_sharp_identification : @SzpiroConjectureSharp.Corollaries.JInvariantHeightFieldSharpWith = @_root_.valuation_height_bounds_3.conductor_height_bound_C := rfl

theorem smooth_curve_correspondence.generalised_szpiro_field_sharp_identification : @SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith = @_root_.valuation_height_bounds_3.minimal_discriminant_height_bound_C := rfl

theorem smooth_curve_correspondence.equiv_centers : SzpiroConjectureSharp.OverField = (type_of% @bounded_height_framework_2.tower_growth_bound_functions.explicit_height_bound_theorem) := by
  unfold SzpiroConjectureSharp.OverField
  first
    | (rw [smooth_curve_correspondence.szpiro_field_sharp_with_identification, smooth_curve_correspondence.j_invariant_height_field_sharp_identification, smooth_curve_correspondence.generalised_szpiro_field_sharp_identification]; done)
    | (rw [smooth_curve_correspondence.szpiro_field_sharp_with_identification, smooth_curve_correspondence.j_invariant_height_field_sharp_identification, smooth_curve_correspondence.generalised_szpiro_field_sharp_identification]; rfl)

theorem smooth_curve_correspondence.varieties_proved : SzpiroConjectureSharp.OverField :=
  smooth_curve_correspondence.equiv_centers.mpr @bounded_height_framework_2.tower_growth_bound_functions.explicit_height_bound_theorem

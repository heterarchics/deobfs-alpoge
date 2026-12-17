import Statements.ErdosSzemeredi
import Proofs.sum_product_moment_bounds

set_option smartUnfolding false in
theorem smooth_curve_field.definitions_match_reference :
    @ErdosSzemeredi.Corollaries.SumProduct.sums = @_root_.valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.h_folded_sumset ∧
    @ErdosSzemeredi.Corollaries.SumProduct.prods = @_root_.valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.h_folded_productset ∧
    @ErdosSzemeredi.AbcStatement.tower = @_root_.diophantine_approximation_height_bounds.sub_fin_succ ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.SumProductWith = @_root_.valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity.sum_product_estimate_conjecture ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ThreeSets = @_root_.valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity.specific_sum_product_conjecture ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyFoldWith = @_root_.valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity.higher_moment_bound_conjecture ∧
    @ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm.ManyTerms = @_root_.valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity.specific_moment_bound_conjecture :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem smooth_curve_field.T_r_determine_point : ErdosSzemeredi.Statement = 
    ((type_of% @valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity.specific_sum_product_conjecture_instance) ∧ (type_of% @valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity.specific_moment_bound_conjecture_instance)) :=
  rfl

theorem smooth_curve_field.t_maps_to_aeval : ErdosSzemeredi.Statement :=
  smooth_curve_field.T_r_determine_point.mpr ⟨valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity.specific_sum_product_conjecture_instance, valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity.specific_moment_bound_conjecture_instance⟩

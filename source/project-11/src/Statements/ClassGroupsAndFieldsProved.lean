import Statements.ClassGroupsAndFields
import Proofs.good_function_bounds

set_option smartUnfolding false in
theorem smooth_curve_field_correspondence.all_definitions_match_external :
    @ClassGroupsAndFields.AbcStatement.tower = @_root_.diophantine_approximation_height_bounds.sub_fin_succ ∧
    @ClassGroupsAndFields.CountingFields.Subfields = @_root_.malle_conjecture_number_field_counting.finite_dim_number_field ∧
    @ClassGroupsAndFields.CountingFields.AtMost = @_root_.malle_conjecture_number_field_counting.bounded_finite_set ∧
    @ClassGroupsAndFields.CountingFields.index = @_root_.malle_conjecture_number_field_counting.index ∧
    @ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith = @_root_.malle_conjecture_number_field_counting.ramification_counting ∧
    @ClassGroupsAndFields.CountingFields.DiscriminantMultiplicityWith = @_root_.malle_conjecture_number_field_counting.fixed_discriminant_counting ∧
    @ClassGroupsAndFields.CountingFields.NearlyLinearWith = @_root_.malle_conjecture_number_field_counting.discriminant_bound_counting ∧
    @ClassGroupsAndFields.CountingFields.MalleUpperWith = @_root_.malle_conjecture_number_field_counting.index_restricted_counting ∧
    @ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith = @_root_.malle_conjecture_number_field_counting.class_group_torsion_bound_number_field_counting_bounds_3 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith = @_root_.bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds.ramification_counting ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith = @_root_.bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds.fixed_discriminant_counting ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith = @_root_.bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds.discriminant_bound_counting ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith = @_root_.bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds.index_restricted_counting ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith = @_root_.bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds.class_group_torsion_bound_number_field_counting_bounds_3 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant = @_root_.multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.bound_function_d_g ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials = @_root_.multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.bound_properties_conjunction ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.AllCountsWith = @_root_.multivariate_polynomial_homogeneous.minimal_poly_height_bounds.good_function_properties ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst = @_root_.multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.auxiliary_nat_function_definition :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem smooth_curve_field_correspondence.T_r_determine_point :
    ClassGroupsAndFields.Statement = ((type_of% @multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.bound_properties_conjunction_instance) ∧ (type_of% @multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.good_function_properties_for_auxiliary_nat_function)) :=
  rfl

set_option smartUnfolding false in
theorem smooth_curve_field_correspondence.abc_inequality_proved : ClassGroupsAndFields.Statement :=
  smooth_curve_field_correspondence.T_r_determine_point.mpr ⟨multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.bound_properties_conjunction_instance, multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.good_function_properties_for_auxiliary_nat_function⟩

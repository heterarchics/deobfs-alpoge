import Statements.UniformBombieriLang
import Proofs.parametrization_conjectures

theorem smooth_curve_correspondence_2.definitions_match_external_library :
    @UniformBombieriLang.DynamicalSetting.Closed = @_root_.special_subvariety_dynamical_conjectures.ring_like_structure_on_relation ∧
    @UniformBombieriLang.DynamicalSetting.Irred = @_root_.special_subvariety_dynamical_conjectures.is_prime_variety ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Lang = @_root_.transcendence_main_conjectures.number_field_height.orbit_height_bound ∧
    @UniformBombieriLang.BirationalTypes.Regular = @_root_.GT.integrality_condition_valuation_transcendence ∧
    @UniformBombieriLang.BirationalTypes.GeneralType = @_root_.GT.transcendence_basis_derivation_property ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight = @_root_.derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.Dominates = @_root_.derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.points = @_root_.derivation_approximation_framework.span_relation_weighted_sum_generators.morphism_group ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniformly = @_root_.transcendence_main_conjectures.number_field_height.uniform_degree_bound_scheme ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniform = @_root_.transcendence_main_conjectures.number_field_height.separating_polynomial_property_bounded_degree_variety_conjectures ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Count = @_root_.transcendence_main_conjectures.number_field_height.noetherian_fiberwise_analysis :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem smooth_curve_correspondence_2.T_r_determine_point : UniformBombieriLang.Statement = ((type_of% @uniformly_bounded_finite_collection_2.uniformly_bounded_finite_collection) ∧ (type_of% @uniformly_bounded_finite_collection_2.covering_number_bound_conjecture) ∧ (type_of% @uniformly_bounded_finite_collection_2.fiber_card)) :=
  rfl

theorem smooth_curve_correspondence_2.main_gen_properties : UniformBombieriLang.Statement :=
  smooth_curve_correspondence_2.T_r_determine_point.mpr ⟨uniformly_bounded_finite_collection_2.uniformly_bounded_finite_collection, uniformly_bounded_finite_collection_2.covering_number_bound_conjecture, uniformly_bounded_finite_collection_2.fiber_card⟩

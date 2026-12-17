import Statements.SharpMordellConjecture
import Proofs.bounded_height_approximation_2
import Proofs.diophantine_approximation_holds
import Proofs.inductive_hypothesis_bundle

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace milnor_wood_equivalences

theorem definitions_equivalence_bundle :
    @_root_.SharpMordellConjecture.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight = @_root_.bounded_height_framework.height_bound_conjectures_2.pairwise_difference_log_height ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc = @_root_.bounded_height_framework.height_bound_conjectures_2.local_chart_compatibility ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HeightLe = @_root_.bounded_height_framework.height_bound_conjectures_2.dependent_height_comparison_bound ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPluriform = @_root_.bounded_height_framework.height_bound_conjectures_2.laurent_series_derivative_span_condition ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsIntegralForm = @_root_.bounded_height_framework.height_bound_conjectures_2.integer_valued_on_kernel ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HasUnitMass = @_root_.bounded_height_framework.height_bound_conjectures_2.complex_integral_derivative_condition ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.FormsLe = @_root_.bounded_height_framework.height_bound_conjectures_2.height_bound_for_derivative_data ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.extend = @_root_.bounded_height_framework.height_bound_conjectures_2.cast_succ_2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.regularOff = @_root_.bounded_height_framework.height_bound_conjectures_2.valuation_adjoin_subalgebra ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDivisorDisc = @_root_.bounded_height_framework.height_bound_conjectures_2.adic_polynomial_approximation_property ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightLe = @_root_.bounded_height_framework.height_bound_conjectures_2.exists_height_bound_with_embeddings ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPolarForm = @_root_.bounded_height_framework.height_bound_conjectures_2.bounded_coefficient_condition_height_bound_conjectures_3 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PolarFormsLe = @_root_.bounded_height_framework.height_bound_conjectures_2.height_bound_condition_height_bound_conjectures_3 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.SamePoints = @_root_.bounded_height_framework.height_bound_conjectures_2.compatible_algebra_homomorphisms ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.formsOn = @_root_.bounded_height_framework.smooth_proper_integral_curve.kaehler_submodule_span_bounded_height_framework ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.constants = @_root_.bounded_height_framework.smooth_proper_integral_curve.section_ring_hom ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.localRing = @_root_.bounded_height_framework.smooth_proper_integral_curve.stalk_image_subring ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.VanishesAt = @_root_.bounded_height_framework.smooth_proper_integral_curve.integral_element_at_point ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.bound = @_root_.bounded_height_framework.smooth_proper_integral_curve.bound ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.power = @_root_.bounded_height_framework.smooth_proper_integral_curve.omega_tprod ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.pluriformsOn = @_root_.bounded_height_framework.smooth_proper_integral_curve.submodule_span_differential ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsLogarithmic = @_root_.bounded_height_framework.smooth_proper_integral_curve.valuation_subring_condition_field_extension_valuation ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HasValue = @_root_.bounded_height_framework.smooth_proper_integral_curve.maps_to_approximation_maps ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.jacobianWith = @_root_.bounded_height_framework.smooth_proper_integral_curve.jacobian_determinant_field_extension_valuation ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsDualising = @_root_.bounded_height_framework.smooth_proper_integral_curve.derivation_is_jacobian ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodal = @_root_.bounded_height_framework.smooth_proper_integral_curve.derivation_formally_unramified ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsUnitAt = @_root_.bounded_height_framework.smooth_proper_integral_curve.regular_and_invertible ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Value = @_root_.bounded_height_framework.smooth_proper_integral_curve.stalk_eval_at_point ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsFrame = @_root_.bounded_height_framework.smooth_proper_integral_curve.base_change_fiber_data ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsImage = @_root_.bounded_height_framework.smooth_proper_integral_curve.nonvanishing_at_points ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPresentation = @_root_.bounded_height_framework.smooth_proper_integral_curve.good_frame_structure_algebraic_number_theory_minkowski ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Base = @_root_.bounded_height_framework.smooth_proper_integral_curve.Base ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodalChart = @_root_.bounded_height_framework.smooth_proper_integral_curve.derivation_condition_on_open ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsAmple = @_root_.bounded_height_framework.smooth_proper_integral_curve.integral_closeness_condition ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.primeSum = @_root_.bounded_height_framework.height_bound_conjectures_2.sum_log_abs_norm_places ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPointedCurve = @_root_.bounded_height_framework.height_bound_conjectures_2.smooth_subalgebra_with_pole_count ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.GoodReduction = @_root_.bounded_height_framework.height_bound_conjectures_2.height_bounds_product_formula ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsMarkedDisc = @_root_.bounded_height_framework.height_bound_conjectures_2.approximation_property_height_bound_conjectures_3 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedReduction = @_root_.bounded_height_framework.height_bound_conjectures_2.good_reduction_property ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightLe = @_root_.bounded_height_framework.height_bound_conjectures_2.height_bound_property_height_bound_conjectures_3_3 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorReduction = @_root_.bounded_height_framework.height_bound_conjectures_2.smooth_formally_unramified_subalgebra :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem nested_bound_equivalence : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound = @_root_.bounded_height_framework.height_bound_conjectures_2.iterated_ackermann_composite_height_bound_conjectures_3 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound _root_.bounded_height_framework.height_bound_conjectures_2.iterated_ackermann_composite_height_bound_conjectures_3
  rw [definitions_equivalence_bundle.1]

theorem point_height_at_equivalence : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightAt = @_root_.bounded_height_framework.height_bound_conjectures_2.uniform_height_bound_statement_height_bound_conjectures_3_2 := rfl

theorem point_height_diagonal_equivalence : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal = @_root_.bounded_height_framework.height_bound_conjectures_2.computability_and_bound_for_iter22 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal _root_.bounded_height_framework.height_bound_conjectures_2.computability_and_bound_for_iter22
  rw [nested_bound_equivalence, point_height_at_equivalence]

theorem marked_height_at_equivalence : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightAt = @_root_.bounded_height_framework.height_bound_conjectures_2.uniform_height_bound_statement_height_bound_conjectures_3_3 := rfl

theorem divisor_height_at_eq_ref : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightAt = @_root_.bounded_height_framework.height_bound_conjectures_2.height_bound_for_radical_ideals := rfl

theorem pair_height_with_eq_ref : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith = @_root_.bounded_height_framework.height_bound_conjectures_2.bounded_growth_bound := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith _root_.bounded_height_framework.height_bound_conjectures_2.bounded_growth_bound
  rw [marked_height_at_equivalence, divisor_height_at_eq_ref]

theorem pair_height_diagonal_eq_ref : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal = @_root_.bounded_height_framework.height_bound_conjectures_2.bounded_growth_computable := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal _root_.bounded_height_framework.height_bound_conjectures_2.bounded_growth_computable
  rw [nested_bound_equivalence, pair_height_with_eq_ref]

abbrev smooth_curve_to_alt {F : Type} [Field F] (C : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F) : _root_.bounded_height_framework.smooth_proper_integral_curve F :=
  @_root_.bounded_height_framework.smooth_proper_integral_curve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev alt_to_smooth_curve {F : Type} [Field F] (C : _root_.bounded_height_framework.smooth_proper_integral_curve F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev smooth_curve_pair_to_alt {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) : _root_.bounded_height_framework.smooth_proper_integral_curve.Pair F :=
  @_root_.bounded_height_framework.smooth_proper_integral_curve.Pair.mk F _ (smooth_curve_to_alt P.C) P.x P.Δ P.closed P.off

abbrev pair_instance_from_basis {F : Type} [Field F] (P : _root_.bounded_height_framework.smooth_proper_integral_curve.Pair F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.mk F _ (alt_to_smooth_curve P.C) P.x P.Δ P.closed P.off

abbrev pair_split_to_alt {F : Type} [Field F] {P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.Split E n) : (smooth_curve_pair_to_alt P).matrix_split_data E n :=
  @_root_.bounded_height_framework.smooth_proper_integral_curve.Pair.matrix_split_data.mk F _ (smooth_curve_pair_to_alt P) E _ _ n (smooth_curve_to_alt σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev main_result_130 {F : Type} [Field F] {P : _root_.bounded_height_framework.smooth_proper_integral_curve.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.matrix_split_data E n) : (pair_instance_from_basis P).Split E n :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.Split.mk F _ (pair_instance_from_basis P) E _ _ n (alt_to_smooth_curve σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev nodal_family_to_alt (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily) : _root_.bounded_height_framework.smooth_proper_integral_curve.geometric_setup_field_extension_valuation :=
  @_root_.bounded_height_framework.smooth_proper_integral_curve.geometric_setup_field_extension_valuation.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.properBase Φ.connected Φ.θ Φ.ne Φ.c
    Φ.chart

abbrev alt_to_nodal_family (Φ : _root_.bounded_height_framework.smooth_proper_integral_curve.geometric_setup_field_extension_valuation) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.number_field_spec_is_proper Φ.connected Φ.θ Φ.ne Φ.c
    Φ.local_deriv_bound

abbrev pointed_family_to_alt (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) : _root_.bounded_height_framework.smooth_proper_integral_curve.geometric_setup_structure :=
  @_root_.bounded_height_framework.smooth_proper_integral_curve.geometric_setup_structure.mk (nodal_family_to_alt Φ.toNodalFamily) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.equation

abbrev alt_to_pointed_family (Φ : _root_.bounded_height_framework.smooth_proper_integral_curve.geometric_setup_structure) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily.mk (alt_to_nodal_family Φ.togeometric_setup_field_extension_valuation) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.eqn_poly

abbrev weil_family_to_alt (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily) : _root_.bounded_height_framework.smooth_proper_integral_curve.presentation_data_field_extension_valuation :=
  @_root_.bounded_height_framework.smooth_proper_integral_curve.presentation_data_field_extension_valuation.mk (pointed_family_to_alt Φ.toPointedFamily) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos Φ.presentation

abbrev alt_to_weil_family (Φ : _root_.bounded_height_framework.smooth_proper_integral_curve.presentation_data_field_extension_valuation) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily.mk (alt_to_pointed_family Φ.togeometric_setup_structure) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.composition_is_well_behaved Φ.pos Φ.presentation

abbrev pair_function_to_alt (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) : _root_.bounded_height_framework.smooth_proper_integral_curve.pair_height_function :=
  fun F choice_I2_lower_bound choice_alpha_exponential_bound P => @h F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P)

abbrev pair_is_dependent (h : _root_.bounded_height_framework.smooth_proper_integral_curve.pair_height_function) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction :=
  fun F choice_I2_lower_bound choice_alpha_exponential_bound P => @h F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P)

theorem has_height_implies_abstract_has_height (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) (w : ℝ)
    (H : Φ.HasHeight s r k n P w) : (pointed_family_to_alt Φ).height_ratio_via_pullback s r k n (smooth_curve_pair_to_alt P) w := by
  obtain ⟨E, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, σ, epsilon_index⟩ := H
  exact ⟨E, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, pair_split_to_alt σ, epsilon_index⟩

theorem abstract_has_height_implies_has_height (Φ : _root_.bounded_height_framework.smooth_proper_integral_curve.geometric_setup_structure) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.bounded_height_framework.smooth_proper_integral_curve.Pair F) (w : ℝ)
    (H : Φ.height_ratio_via_pullback s r k n P w) : (alt_to_pointed_family Φ).HasHeight s r k n (pair_instance_from_basis P) w := by
  obtain ⟨E, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, σ, epsilon_index⟩ := H
  exact ⟨E, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, main_result_130 σ, epsilon_index⟩

theorem is_height_of_psi_implies_abstract (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n h) :
    _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_height_by_presentation γ n (pair_function_to_alt h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (alt_to_weil_family Φ)
  exact ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw =>
    @hc F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P) w hg (abstract_has_height_implies_has_height Φ.togeometric_setup_structure Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem abstract_implies_is_height_of_psi (γ n : ℕ) (h : _root_.bounded_height_framework.smooth_proper_integral_curve.pair_height_function) (H : _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_height_by_presentation γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n (pair_is_dependent h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (weil_family_to_alt Φ)
  exact ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw =>
    @hc F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P) w hg (has_height_implies_abstract_has_height Φ.toPointedFamily Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem is_psi_height_implies_abstract (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n h) :
    _root_.bounded_height_framework.smooth_proper_integral_curve.uniform_approximation_property_field_extension_valuation γ n (pair_function_to_alt h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨pointed_family_to_alt Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (alt_to_smooth_curve C) x y, hk, hp, ?_⟩
  intro F choice_I2_lower_bound choice_alpha_exponential_bound P hg hd
  obtain ⟨w, ⟨E, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, σ, epsilon_index⟩, hc⟩ := @hw F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P) hg hd
  exact ⟨w, ⟨E, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, pair_split_to_alt σ, epsilon_index⟩, hc⟩

theorem teichmuller_cocycle (γ n : ℕ) (h : _root_.bounded_height_framework.smooth_proper_integral_curve.pair_height_function) (H : _root_.bounded_height_framework.smooth_proper_integral_curve.uniform_approximation_property_field_extension_valuation γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n (pair_is_dependent h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨alt_to_pointed_family Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (smooth_curve_to_alt C) x y, hk, hp, ?_⟩
  intro F choice_I2_lower_bound choice_alpha_exponential_bound P hg hd
  obtain ⟨w, ⟨E, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, σ, epsilon_index⟩, hc⟩ := @hw F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P) hg hd
  exact ⟨w, ⟨E, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, main_result_130 σ, epsilon_index⟩, hc⟩

theorem psi_exists_implies_abstract_psi_exists (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists) : _root_.bounded_height_framework.smooth_proper_integral_curve.height_function_uniqueness := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨pair_function_to_alt h, is_height_of_psi_implies_abstract γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (pair_is_dependent h')).1 (abstract_implies_is_height_of_psi γ n h' H')
    exact ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P hg hd => @hc F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact is_height_of_psi_implies_abstract γ n (pair_is_dependent h') ((hu (pair_is_dependent h')).2 ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P hg hd => @hc F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P) hg hd⟩)

theorem abstract_psi_height_implies_psi_exists (H : _root_.bounded_height_framework.smooth_proper_integral_curve.height_function_uniqueness) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨pair_is_dependent h, abstract_implies_is_height_of_psi γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (pair_function_to_alt h')).1 (is_height_of_psi_implies_abstract γ n h' H')
    exact ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P hg hd => @hc F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact abstract_implies_is_height_of_psi γ n (pair_function_to_alt h') ((hu (pair_function_to_alt h')).2 ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P hg hd => @hc F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P) hg hd⟩)

theorem sharp_mordell_all_implies_abstract (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll) : _root_.bounded_height_framework.smooth_proper_integral_curve.height_asymptotic_bound_field_extension_valuation_3 := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (pair_is_dependent h) (abstract_implies_is_height_of_psi γ n h hh)
  exact ⟨C, fun F choice_I2_lower_bound choice_alpha_exponential_bound hr P hg hd => @hC F choice_I2_lower_bound choice_alpha_exponential_bound hr (pair_instance_from_basis P) hg hd⟩

theorem abstract_implies_sharp_mordell_all (H : _root_.bounded_height_framework.smooth_proper_integral_curve.height_asymptotic_bound_field_extension_valuation_3) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (pair_function_to_alt h) (is_height_of_psi_implies_abstract γ n h hh)
  exact ⟨C, fun F choice_I2_lower_bound choice_alpha_exponential_bound hr P hg hd => @hC F choice_I2_lower_bound choice_alpha_exponential_bound hr (smooth_curve_pair_to_alt P) hg hd⟩

theorem finite_bad_implies_abstract (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad) : _root_.bounded_height_framework.smooth_proper_integral_curve.finite_bad_locus_property_field_extension_valuation_3 :=
  fun F choice_I2_lower_bound choice_alpha_exponential_bound P => @H F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P)

theorem abstract_implies_finite_bad (H : _root_.bounded_height_framework.smooth_proper_integral_curve.finite_bad_locus_property_field_extension_valuation_3) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad :=
  fun F choice_I2_lower_bound choice_alpha_exponential_bound P => @H F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P)

theorem complete_implies_abstract (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete) : _root_.bounded_height_framework.smooth_proper_integral_curve.distance_completeness := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => weil_family_to_alt (Φ i), fun F choice_I2_lower_bound choice_alpha_exponential_bound P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P) hg hd
  exact ⟨i, w, has_height_implies_abstract_has_height (Φ i).toPointedFamily (Φ i).s (Φ i).r (Φ i).k m (pair_instance_from_basis P) w hw⟩

theorem abstract_implies_complete (H : _root_.bounded_height_framework.smooth_proper_integral_curve.distance_completeness) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => alt_to_weil_family (Φ i), fun F choice_I2_lower_bound choice_alpha_exponential_bound P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P) hg hd
  exact ⟨i, w, abstract_has_height_implies_has_height (Φ i).togeometric_setup_structure (Φ i).s (Φ i).r (Φ i).k m (smooth_curve_pair_to_alt P) w hw⟩

theorem comparable_implies_abstract (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable) : _root_.bounded_height_framework.smooth_proper_integral_curve.height_comparison_between_forms := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (alt_to_weil_family Φ) (alt_to_weil_family Ψ) g m h
  exact ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P w w' hg hw hw' => @hc F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P) w w' hg
    (abstract_has_height_implies_has_height Φ.togeometric_setup_structure Φ.s Φ.r Φ.k m P w hw) (abstract_has_height_implies_has_height Ψ.togeometric_setup_structure Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem comparable_implies (H : _root_.bounded_height_framework.smooth_proper_integral_curve.height_comparison_between_forms) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (weil_family_to_alt Φ) (weil_family_to_alt Ψ) g m h
  exact ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P w w' hg hw hw' => @hc F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P) w w' hg
    (has_height_implies_abstract_has_height Φ.toPointedFamily Φ.s Φ.r Φ.k m P w hw) (has_height_implies_abstract_has_height Ψ.toPointedFamily Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem psi_of_one_implies_height_predicate_implication (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne) : _root_.bounded_height_framework.smooth_proper_integral_curve.height_predicate_implication := by
  intro γ n h1 h2 h hh
  exact is_height_of_psi_implies_abstract γ n (pair_is_dependent h) (H γ n h1 h2 (pair_is_dependent h) (teichmuller_cocycle γ n h hh))

theorem oneOf (H : _root_.bounded_height_framework.smooth_proper_integral_curve.height_predicate_implication) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne := by
  intro γ n h1 h2 h hh
  exact abstract_implies_is_height_of_psi γ n (pair_function_to_alt h) (H γ n h1 h2 (pair_function_to_alt h) (is_psi_height_implies_abstract γ n h hh))

theorem sharp_mordell_all_with_implies_height_bound (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G) : _root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_with_error_function_field_extension_valuation G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (pair_is_dependent h) (abstract_implies_is_height_of_psi γ n h hh)
  exact ⟨c, fun s F choice_I2_lower_bound choice_alpha_exponential_bound hr hs P hg hd => @hc s F choice_I2_lower_bound choice_alpha_exponential_bound hr hs (pair_instance_from_basis P) hg hd⟩

theorem implies_sharp_mordell_all_with (G : ℕ → ℕ) (H : _root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_with_error_function_field_extension_valuation G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (pair_function_to_alt h) (is_height_of_psi_implies_abstract γ n h hh)
  exact ⟨c, fun s F choice_I2_lower_bound choice_alpha_exponential_bound hr hs P hg hd => @hc s F choice_I2_lower_bound choice_alpha_exponential_bound hr hs (smooth_curve_pair_to_alt P) hg hd⟩

theorem disc_le_of_mapped_pair_eq {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.bounded_height_framework.smooth_proper_integral_curve.Pair.pair_height_property (smooth_curve_pair_to_alt P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe P := rfl

theorem pair_disc_le_equals_opaque_height_property {F : Type} [Field F] [NumberField F] (P : _root_.bounded_height_framework.smooth_proper_integral_curve.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe (pair_instance_from_basis P) = _root_.bounded_height_framework.smooth_proper_integral_curve.Pair.pair_height_property P := rfl

theorem disc_height_of_mapped_pair_eq {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.bounded_height_framework.smooth_proper_integral_curve.minimal_bound_def F (smooth_curve_pair_to_alt P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (disc_le_of_mapped_pair_eq P)

theorem valueOf {F : Type} [Field F] [NumberField F] (P : _root_.bounded_height_framework.smooth_proper_integral_curve.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F (pair_instance_from_basis P) = _root_.bounded_height_framework.smooth_proper_integral_curve.minimal_bound_def F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (pair_disc_le_equals_opaque_height_property P)

theorem disc_is_psi_implies_uniform_bound (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi) : _root_.bounded_height_framework.smooth_proper_integral_curve.uniform_bound_property_field_extension_valuation_2 := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := is_height_of_psi_implies_abstract γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw => ?_⟩
  rw [← valueOf P]
  exact @hc F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw

theorem uniform_bound_implies_disc_is_psi (H : _root_.bounded_height_framework.smooth_proper_integral_curve.uniform_bound_property_field_extension_valuation_2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := abstract_implies_is_height_of_psi γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw => ?_⟩
  rw [← disc_height_of_mapped_pair_eq P]
  exact @hc F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw

theorem sharp_mordell_disc_implies_growth_bound (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G) : _root_.bounded_height_framework.smooth_proper_integral_curve.growth_bound_with_error_function G := by
  intro s F choice_I2_lower_bound choice_alpha_exponential_bound P hr hy hs
  rw [← valueOf P]
  exact @H s F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P) hr hy hs

theorem implies_sharp_mordell_disc (G : ℕ → ℕ) (H : _root_.bounded_height_framework.smooth_proper_integral_curve.growth_bound_with_error_function G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G := by
  intro s F choice_I2_lower_bound choice_alpha_exponential_bound P hr hy hs
  rw [← disc_height_of_mapped_pair_eq P]
  exact @H s F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P) hr hy hs

theorem discs_of_weil_implies_exact_height_shift (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil) : _root_.bounded_height_framework.smooth_proper_integral_curve.exact_height_shift_field_extension_valuation_2 := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (alt_to_pointed_family Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw =>
    (congrFun (pair_disc_le_equals_opaque_height_property P) (w + c)).mp (@hc F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P) w hg (abstract_has_height_implies_has_height Φ s r k n P w hw))⟩

theorem exact_height_shift_implies_discs_of_weil (H : _root_.bounded_height_framework.smooth_proper_integral_curve.exact_height_shift_field_extension_valuation_2) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (pointed_family_to_alt Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw =>
    (congrFun (disc_le_of_mapped_pair_eq P) (w + c)).mp (@hc F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P) w hg (has_height_implies_abstract_has_height Φ s r k n P w hw))⟩

theorem sharp_mordell_explicit_implies_bounded_approximation (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G) : _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_height_approximation_property G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := is_height_of_psi_implies_abstract γ n _ hp Φ
    refine ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw => ?_⟩
    rw [← valueOf P]
    exact @hc F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw
  · intro r s ε hr hs he F choice_I2_lower_bound choice_alpha_exponential_bound hd P hg hn
    rw [← valueOf P]
    exact @hi r s ε hr hs he F choice_I2_lower_bound choice_alpha_exponential_bound hd (pair_instance_from_basis P) hg hn

theorem sharp_mordell_explicit_implies_smooth_curve_variant (G : ℕ → ℕ) (H : _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_height_approximation_property G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := abstract_implies_is_height_of_psi γ n _ hp Φ
    refine ⟨c, fun F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw => ?_⟩
    rw [← disc_height_of_mapped_pair_eq P]
    exact @hc F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw
  · intro r s ε hr hs he F choice_I2_lower_bound choice_alpha_exponential_bound hd P hg hn
    rw [← disc_height_of_mapped_pair_eq P]
    exact @hi r s ε hr hs he F choice_I2_lower_bound choice_alpha_exponential_bound hd (smooth_curve_pair_to_alt P) hg hn

theorem sharp_mordell_with_implies_height_approximation_error (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G) : _root_.bounded_height_framework.smooth_proper_integral_curve.height_approximation_with_error G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (pair_is_dependent h) (teichmuller_cocycle γ n h hh)
  exact ⟨c, fun s F choice_I2_lower_bound choice_alpha_exponential_bound hr hs P hg hd => @hc s F choice_I2_lower_bound choice_alpha_exponential_bound hr hs (pair_instance_from_basis P) hg hd⟩

theorem implies_sharp_mordell_with (G : ℕ → ℕ) (H : _root_.bounded_height_framework.smooth_proper_integral_curve.height_approximation_with_error G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (pair_function_to_alt h) (is_psi_height_implies_abstract γ n h hh)
  exact ⟨c, fun s F choice_I2_lower_bound choice_alpha_exponential_bound hr hs P hg hd => @hc s F choice_I2_lower_bound choice_alpha_exponential_bound hr hs (smooth_curve_pair_to_alt P) hg hd⟩

theorem weil_of_discs_implies_additive_error_bound (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs) : _root_.bounded_height_framework.smooth_proper_integral_curve.additive_error_bound := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (alt_to_pointed_family Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw
  obtain ⟨E, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, σ, epsilon_index⟩ := hw
  exact @hc F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P) w hg ⟨E, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, main_result_130 σ, epsilon_index⟩

theorem val_prop_12_valuation_main_theorems_3 (H : _root_.bounded_height_framework.smooth_proper_integral_curve.additive_error_bound) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (pointed_family_to_alt Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F choice_I2_lower_bound choice_alpha_exponential_bound P w hg hw
  obtain ⟨E, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, σ, epsilon_index⟩ := hw
  exact @hc F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P) w hg ⟨E, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, pair_split_to_alt σ, epsilon_index⟩

theorem sharp_mordell_implies_bounded_approximation (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell) : _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_approximation_conjecture := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (pair_is_dependent h) (teichmuller_cocycle γ n h hh)
  exact ⟨C, fun F choice_I2_lower_bound choice_alpha_exponential_bound hr P hg hd => @hC F choice_I2_lower_bound choice_alpha_exponential_bound hr (pair_instance_from_basis P) hg hd⟩

theorem sharp_mordell_from_bounded_approximation (H : _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_approximation_conjecture) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (pair_function_to_alt h) (is_psi_height_implies_abstract γ n h hh)
  exact ⟨C, fun F choice_I2_lower_bound choice_alpha_exponential_bound hr P hg hd => @hC F choice_I2_lower_bound choice_alpha_exponential_bound hr (smooth_curve_pair_to_alt P) hg hd⟩

theorem pointed_height_implies_height_bound_conjecture (g n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n) : _root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_conjecture_field_extension_valuation g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (alt_to_pointed_family Φ) ν ν' s r k ha (fun K i C x y => @hf K i (smooth_curve_to_alt C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound P σ S
  exact @hB F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound (pair_instance_from_basis P) (main_result_130 σ) S

theorem implies_pointed_height (g n : ℕ) (h : _root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_conjecture_field_extension_valuation g n) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (pointed_family_to_alt Φ) ν ν' s r k ha (fun K i C x y => @hf K i (alt_to_smooth_curve C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound P σ S
  exact @hB F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound (smooth_curve_pair_to_alt P) (pair_split_to_alt σ) S

theorem splitting_properties_implies_pair_extension_existence (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties) : _root_.bounded_height_framework.smooth_proper_integral_curve.pair_extension_existence := by
  intro F choice_I2_lower_bound choice_alpha_exponential_bound P E choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound
  obtain ⟨h1, E', aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, commutator_prop_imp, h_exponential_bound, ⟨σ⟩⟩ := @h F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P) E choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound
  exact ⟨fun n τ => h1 n (main_result_130 τ), E', aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, commutator_prop_imp, h_exponential_bound, ⟨pair_split_to_alt σ⟩⟩

theorem generated_set_level_k (h : _root_.bounded_height_framework.smooth_proper_integral_curve.pair_extension_existence) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties := by
  intro F choice_I2_lower_bound choice_alpha_exponential_bound P E choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound
  obtain ⟨h1, E', aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, commutator_prop_imp, h_exponential_bound, ⟨σ⟩⟩ := @h F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P) E choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound
  exact ⟨fun n τ => h1 n (pair_split_to_alt τ), E', aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication, commutator_prop_imp, h_exponential_bound, ⟨main_result_130 σ⟩⟩

theorem inverse {F : Type} [Field F] [NumberField F] :
    (∀ P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F, pair_instance_from_basis (smooth_curve_pair_to_alt P) = P ∧ (smooth_curve_pair_to_alt P).C.genus_2 = P.C.genus ∧
      (smooth_curve_pair_to_alt P).frame_degree = P.degree ∧ (smooth_curve_pair_to_alt P).arithmetic_invariant = P.conductor) ∧
    (∀ P : _root_.bounded_height_framework.smooth_proper_integral_curve.Pair F, smooth_curve_pair_to_alt (pair_instance_from_basis P) = P) ∧
    (∀ Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily, alt_to_weil_family (weil_family_to_alt Φ) = Φ) ∧ ∀ Φ : _root_.bounded_height_framework.smooth_proper_integral_curve.presentation_data_field_extension_valuation, weil_family_to_alt (alt_to_weil_family Φ) = Φ :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem sharp_mordell_24_iff_height_bound_with_error : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_with_error_function_field_extension_valuation (_root_.bounded_height_framework.height_bound_conjectures_2.iterated_ackermann_composite_height_bound_conjectures_3 24) := by
  rw [nested_bound_equivalence]
  exact ⟨sharp_mordell_all_with_implies_height_bound _, implies_sharp_mordell_all_with _⟩

theorem sharp_mordell_disc_nested_bound_24_iff : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.bounded_height_framework.smooth_proper_integral_curve.growth_bound_with_error_function (_root_.bounded_height_framework.height_bound_conjectures_2.iterated_ackermann_composite_height_bound_conjectures_3 24) := by
  rw [nested_bound_equivalence]
  exact ⟨sharp_mordell_disc_implies_growth_bound _, implies_sharp_mordell_disc _⟩

theorem least : _root_.SharpMordellConjecture.Least ↔ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.bounded_height_framework.smooth_proper_integral_curve.Pair F),
    2 < 2 * P.C.genus_2 + P.frame_degree → IsGLB {h | P.pair_height_property h} (_root_.bounded_height_framework.smooth_proper_integral_curve.minimal_bound_def F P) :=
  ⟨fun H F choice_I2_lower_bound choice_alpha_exponential_bound P hy => @H F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P) hy, fun H F choice_I2_lower_bound choice_alpha_exponential_bound P hy => @H F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P) hy⟩

theorem affine_ratio_map (G : ℕ → ℕ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscMordell G ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.height_upper_bound_with_growth G := by
  constructor
  · intro h s F choice_I2_lower_bound choice_alpha_exponential_bound P
    exact @h s F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P)
  · intro h s F choice_I2_lower_bound choice_alpha_exponential_bound P
    exact @h s F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P)

theorem line (n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.LineHeightWith n r a b B ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.root_separation_bound_statement n r a b B := by
  constructor
  · intro h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound P
    exact @h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound (pair_instance_from_basis P)
  · intro h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound P
    exact @h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound (smooth_curve_pair_to_alt P)

theorem point (g r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscHeightAt g r ε B ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.main_bound_statement g r ε B := by
  constructor
  · intro h F choice_I2_lower_bound choice_alpha_exponential_bound C
    exact @h F choice_I2_lower_bound choice_alpha_exponential_bound (alt_to_smooth_curve C)
  · intro h F choice_I2_lower_bound choice_alpha_exponential_bound C
    exact @h F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_to_alt C)

theorem height_with_iff (g r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightWith g r a b B ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_property_field_extension_valuation g r a b B := by
  constructor
  · intro h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound C
    exact @h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound (alt_to_smooth_curve C)
  · intro h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound C
    exact @h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound (smooth_curve_to_alt C)

theorem pair (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairHeightAt g n r ε B ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.pair_bound_statement g n r ε B := by
  constructor
  · intro h F choice_I2_lower_bound choice_alpha_exponential_bound P
    exact @h F choice_I2_lower_bound choice_alpha_exponential_bound (pair_instance_from_basis P)
  · intro h F choice_I2_lower_bound choice_alpha_exponential_bound P
    exact @h F choice_I2_lower_bound choice_alpha_exponential_bound (smooth_curve_pair_to_alt P)

theorem pole (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PoleHeightAt g n r ε B ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.extension_character_bound_statement g n r ε B := by
  constructor
  · intro h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound P
    exact @h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound (pair_instance_from_basis P)
  · intro h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound P
    exact @h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound (smooth_curve_pair_to_alt P)

theorem canonical (g n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalHeightWith g n r a b B ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.uniform_height_bound_field_extension_valuation_2 g n r a b B := by
  constructor
  · intro h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound P C
    exact @h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound (pair_instance_from_basis P) (alt_to_smooth_curve C)
  · intro h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound P C
    exact @h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound (smooth_curve_pair_to_alt P) (smooth_curve_to_alt C)

theorem forms (g n d : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorFormsAt g n d ε B ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.height_inequality_property_field_extension_valuation g n d ε B := by
  constructor
  · intro h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound P σ S
    exact @h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound (pair_instance_from_basis P) (main_result_130 σ) S
  · intro h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound P σ S
    exact @h F E choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 choice_n0_cubic_bound (smooth_curve_pair_to_alt P) (pair_split_to_alt σ) S

theorem psi_fibre_iff : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiFibre ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.base_case_approximation_field_extension_valuation :=
  ⟨fun ⟨h, H⟩ => ⟨_, is_psi_height_implies_abstract 0 4 h H⟩, fun ⟨h, H⟩ => ⟨_, teichmuller_cocycle 0 4 h H⟩⟩

theorem height_ackermann_bounds_iff : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.inductive_hypothesis_bundle_field_extension_valuation := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds _root_.bounded_height_framework.smooth_proper_integral_curve.inductive_hypothesis_bundle_field_extension_valuation
  exact forall_congr' fun s => and_congr (forall_congr' fun n => imp_congr_right fun _ => line _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => and_congr
      (imp_congr_right fun _ => and_congr (point _ _ _ _) (height_with_iff _ _ _ _ _))
      (forall_congr' fun n => imp_congr_right fun _ => and_congr (pair _ _ _ _ _) (pole _ _ _ _ _)))

theorem canonical_ackermann_bounds_iff_milnor_wood_equivalences : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.inductive_step_property_field_extension_valuation := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds _root_.bounded_height_framework.smooth_proper_integral_curve.inductive_step_property_field_extension_valuation
  exact forall_congr' fun s => forall_congr' fun g => forall_congr' fun n =>
    imp_congr_right fun _ => imp_congr_right fun _ => canonical _ _ _ _ _ _

theorem divisor_ackermann_bounds_iff_milnor_wood_equivalences : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.combined_inductive_property := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds _root_.bounded_height_framework.smooth_proper_integral_curve.combined_inductive_property
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem named (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_height_approximation_property G :=
  ⟨sharp_mordell_explicit_implies_bounded_approximation G, sharp_mordell_explicit_implies_smooth_curve_variant G⟩

theorem sharp_mordell_all_with_iff (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_with_error_function_field_extension_valuation G :=
  ⟨sharp_mordell_all_with_implies_height_bound G, implies_sharp_mordell_all_with G⟩

theorem le_subsingleton (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.height_approximation_with_error G :=
  ⟨sharp_mordell_with_implies_height_approximation_error G, implies_sharp_mordell_with G⟩

theorem divisor_forms_iff : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.diophantine_approximation_property_field_extension_valuation := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms _root_.bounded_height_framework.smooth_proper_integral_curve.diophantine_approximation_property_field_extension_valuation
  rw [nested_bound_equivalence]
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem explicit_inequalities_iff : _root_.SharpMordellConjecture.ExplicitInequalities ↔
    ((_root_.bounded_height_framework.smooth_proper_integral_curve.bounded_height_approximation_property fun s => ack 19 (s + 5)) ∧
      _root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_with_error_function_field_extension_valuation fun s => ack 19 (s + 5)) := by
  unfold _root_.SharpMordellConjecture.ExplicitInequalities
  rw [named, sharp_mordell_all_with_iff]

theorem sharp_inequality_iff_three_conditions : _root_.SharpMordellConjecture.SharpInequality ↔
    (_root_.bounded_height_framework.smooth_proper_integral_curve.height_function_uniqueness ∧ _root_.bounded_height_framework.smooth_proper_integral_curve.height_asymptotic_bound_field_extension_valuation_3 ∧ _root_.bounded_height_framework.smooth_proper_integral_curve.finite_bad_locus_property_field_extension_valuation_3) :=
  and_congr ⟨psi_exists_implies_abstract_psi_exists, abstract_psi_height_implies_psi_exists⟩ (and_congr ⟨sharp_mordell_all_implies_abstract, abstract_implies_sharp_mordell_all⟩ ⟨finite_bad_implies_abstract, abstract_implies_finite_bad⟩)

theorem comparisons_iff_four_conditions : _root_.SharpMordellConjecture.Comparisons ↔
    (_root_.bounded_height_framework.smooth_proper_integral_curve.distance_completeness ∧ _root_.bounded_height_framework.smooth_proper_integral_curve.height_comparison_between_forms ∧ _root_.bounded_height_framework.smooth_proper_integral_curve.height_predicate_implication ∧
      _root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_with_error_function_field_extension_valuation (_root_.bounded_height_framework.height_bound_conjectures_2.iterated_ackermann_composite_height_bound_conjectures_3 24)) :=
  and_congr ⟨complete_implies_abstract, abstract_implies_complete⟩ (and_congr ⟨comparable_implies_abstract, comparable_implies⟩ (and_congr ⟨psi_of_one_implies_height_predicate_implication, oneOf⟩ sharp_mordell_24_iff_height_bound_with_error))

theorem explicit_constants_form_iff_conditions : _root_.SharpMordellConjecture.ExplicitConstantsForm ↔
    (_root_.bounded_height_framework.smooth_proper_integral_curve.uniform_bound_property_field_extension_valuation_2 ∧ _root_.bounded_height_framework.smooth_proper_integral_curve.growth_bound_with_error_function (_root_.bounded_height_framework.height_bound_conjectures_2.iterated_ackermann_composite_height_bound_conjectures_3 24) ∧
      _root_.bounded_height_framework.smooth_proper_integral_curve.exact_height_shift_field_extension_valuation_2 ∧ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.bounded_height_framework.smooth_proper_integral_curve.Pair F),
        2 < 2 * P.C.genus_2 + P.frame_degree → IsGLB {h | P.pair_height_property h} (_root_.bounded_height_framework.smooth_proper_integral_curve.minimal_bound_def F P)) :=
  and_congr ⟨disc_is_psi_implies_uniform_bound, uniform_bound_implies_disc_is_psi⟩ (and_congr sharp_mordell_disc_nested_bound_24_iff (and_congr ⟨discs_of_weil_implies_exact_height_shift, exact_height_shift_implies_discs_of_weil⟩ least))

theorem ackermann_bounds_iff_five_conditions : _root_.SharpMordellConjecture.AckermannBounds ↔
    ((_root_.bounded_height_framework.smooth_proper_integral_curve.height_approximation_with_error fun s => ack 19 (s + 5)) ∧
      (_root_.bounded_height_framework.smooth_proper_integral_curve.height_upper_bound_with_growth fun s => ack 19 (s + 5)) ∧
      _root_.bounded_height_framework.smooth_proper_integral_curve.inductive_hypothesis_bundle_field_extension_valuation ∧ _root_.bounded_height_framework.smooth_proper_integral_curve.inductive_step_property_field_extension_valuation ∧ _root_.bounded_height_framework.smooth_proper_integral_curve.combined_inductive_property) := by
  unfold _root_.SharpMordellConjecture.AckermannBounds
  rw [le_subsingleton, affine_ratio_map, height_ackermann_bounds_iff, canonical_ackermann_bounds_iff_milnor_wood_equivalences, divisor_ackermann_bounds_iff_milnor_wood_equivalences]

theorem auxiliary_inequalities_iff_three_conditions : _root_.SharpMordellConjecture.AuxiliaryInequalities ↔
    (_root_.bounded_height_framework.smooth_proper_integral_curve.additive_error_bound ∧ _root_.bounded_height_framework.smooth_proper_integral_curve.base_case_approximation_field_extension_valuation ∧ _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_approximation_conjecture) :=
  and_congr ⟨weil_of_discs_implies_additive_error_bound, val_prop_12_valuation_main_theorems_3⟩ (and_congr psi_fibre_iff ⟨sharp_mordell_implies_bounded_approximation, sharp_mordell_from_bounded_approximation⟩)

theorem families_iff_conditions : _root_.SharpMordellConjecture.Families ↔
    ((∀ g n : ℕ, 2 < 2 * g + n → _root_.bounded_height_framework.smooth_proper_integral_curve.height_bound_conjecture_field_extension_valuation g n) ∧
      _root_.bounded_height_framework.smooth_proper_integral_curve.diophantine_approximation_property_field_extension_valuation ∧ _root_.bounded_height_framework.smooth_proper_integral_curve.pair_extension_existence) :=
  and_congr (forall_congr' fun g => forall_congr' fun n => imp_congr_right fun _ => ⟨pointed_height_implies_height_bound_conjecture g n, implies_pointed_height g n⟩)
    (and_congr divisor_forms_iff ⟨splitting_properties_implies_pair_extension_existence, generated_set_level_k⟩)

theorem rings_iff_two_conditions : _root_.SharpMordellConjecture.Rings ↔
    (_root_.bounded_height_framework.height_bound_conjectures_2.computability_and_bound_for_iter22 ∧ _root_.bounded_height_framework.height_bound_conjectures_2.bounded_growth_computable) :=
  Iff.of_eq (congrArg₂ And point_height_diagonal_equivalence pair_height_diagonal_eq_ref)

end milnor_wood_equivalences

end

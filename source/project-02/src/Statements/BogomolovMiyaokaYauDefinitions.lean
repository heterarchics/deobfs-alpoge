import Statements.BogomolovMiyaokaYau
import Proofs.computable_height_bound_2
import Proofs.fiber_existence_patching

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace smooth_curve_field_eqs

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain

theorem smooth_curve_forms_on_eq : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.formsOn = @bounded_height_framework.smooth_proper_integral_curve.kaehler_submodule_span_bounded_height_framework := rfl
theorem smooth_curve_constants_field_eq : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.constants = @bounded_height_framework.smooth_proper_integral_curve.section_ring_hom := rfl
theorem smooth_curve_local_ring_field_eq : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.localRing = @bounded_height_framework.smooth_proper_integral_curve.stalk_image_subring := rfl
theorem smooth_curve_power_field_eq : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.power = @bounded_height_framework.smooth_proper_integral_curve.omega_tprod := rfl
theorem smooth_curve_pluriforms_on_field_eq : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.pluriformsOn = @bounded_height_framework.smooth_proper_integral_curve.submodule_span_differential := rfl
theorem smooth_curve_has_value_field_eq : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.HasValue = @bounded_height_framework.smooth_proper_integral_curve.maps_to_approximation_maps := rfl
theorem smooth_curve_jacobian_with_field_eq : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.jacobianWith = @bounded_height_framework.smooth_proper_integral_curve.jacobian_determinant_field_extension_valuation := rfl
theorem smooth_curve_is_dualising_field_eq : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsDualising = @bounded_height_framework.smooth_proper_integral_curve.derivation_is_jacobian := rfl
theorem smooth_curve_is_nodal_field_eq : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsNodal = @bounded_height_framework.smooth_proper_integral_curve.derivation_formally_unramified := rfl
theorem smooth_curve_plane_ring_eq_opaque : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.PlaneRing = @bounded_height_framework.smooth_proper_integral_curve.quotient_by_polynomial := rfl
theorem scheme_setting_is_chart_eq_opaque : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsChart = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.good_parametrization_structure := rfl
theorem scheme_setting_wedge_index_eq_opaque : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeIndex = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.exterior_power_cokernel_card := rfl
theorem scheme_setting_node_ring_eq_opaque : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeRing = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.quadric_ring := rfl
theorem scheme_setting_is_node_eq_opaque : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsNode = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.etale_quadric_lift := rfl
theorem is_thick_eq_ref : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsThick = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.prime_power_etale_condition := rfl
theorem node_eq_ref : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Node = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.closed_point_data := rfl
theorem local_eq_ref : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Local = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.modular_action_structure := rfl
theorem rho_eq_ref : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.rho = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.valuation_subring_ring_hom_quadratic_adjoin_valuation := rfl
theorem node_sum_eq_ref : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nodeSum = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.weighted_log_norm_sum_extended_scheme_height_properties := rfl

variable {F : Type} [Field F]

def up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : bounded_height_framework.smooth_proper_integral_curve F :=
  @bounded_height_framework.smooth_proper_integral_curve.mk F _ C.X C.hom C.smooth C.proper C.integral

def down (C : bounded_height_framework.smooth_proper_integral_curve F) : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F :=
  @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem up_down (C : bounded_height_framework.smooth_proper_integral_curve F) : up (down C) = C := rfl
theorem down_up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : down (up C) = C := rfl

theorem forall_transfer {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : bounded_height_framework.smooth_proper_integral_curve F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∀ C, p C) ↔ ∀ C, q C :=
  ⟨fun H C => (h (down C)).mp (H (down C)), fun H C => (h C).mpr (H (up C))⟩

theorem exists_transfer {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : bounded_height_framework.smooth_proper_integral_curve F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∃ C, p C) ↔ ∃ C, q C :=
  ⟨fun ⟨C, H⟩ => ⟨_, (h C).mp H⟩, fun ⟨C, H⟩ => ⟨down C, (h _).mpr H⟩⟩

section
variable (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F)

theorem smooth_curve_forms_eq_up_forms : C.forms = (up C).triple_from_pair := rfl
theorem smooth_curve_genus_eq_up_genus : C.genus = (up C).genus_2 := rfl
theorem pluriforms_eq_up_pluriforms : C.pluriforms = (up C).submodule_infimum_outside_set := rfl
theorem smooth_curve_mass_eq_up_mass : C.mass = (up C).top_val := rfl
theorem eq_restrict : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.restrict F _ C = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.restrict_embedding_to_smaller_subalgebra F _ (up C) := rfl
theorem is_generator_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsGenerator F _ C = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.monic_root_nondeg_deriv F _ (up C) := rfl
theorem integral_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral F _ C = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.to_function_integral F _ (up C) := rfl
theorem wedge_norm_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeNorm F _ C = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.adelic_infimum_product F _ (up C) := rfl
theorem global_sections_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalSections F _ C = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.differential_submodule F _ (up C) := rfl
theorem is_base_change_eq_up {E : Type} [Field E] [Algebra F E] (C' : BogomolovMiyaokaYau.Arithmetic.SmoothCurve E) :
    @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsBaseChange F _ C E _ _ C' = @bounded_height_framework.smooth_proper_integral_curve.scheme_pullback_condition F _ (up C) E _ _ (up C') := rfl

theorem is_model_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsModel F _ C = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.full_reduction_structure_axioms F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem is_frame_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsFrame F _ C = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.base_change_fiber_data F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem is_stable_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable F _ C = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.patching_data_valuation_ring_core F _ (up C) := by
  funext
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.patching_data_valuation_ring_core
  rewrite [is_model_eq_up C]
  rfl

variable [NumberField F]

theorem det_degree_eq_up : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.detDegree F _ _ C = @bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.arithmetic_log_ratio F _ _ (up C) := rfl

theorem nu_eq_up : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu C = bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.scale_selection (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.scale_selection
  rewrite [is_model_eq_up C]
  rfl

theorem tau_eq_up : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau C = bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.power_ring_hom (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.power_ring_hom
  rewrite [is_model_eq_up C]
  rfl

end

theorem bounds_with_iff (g d : ℕ) (ε A : ℝ) : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith g d ε A ↔ bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.height_bound_property_extended_scheme_height_properties g d ε A := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.height_bound_property_extended_scheme_height_properties BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.holds_for_all_ultraproducts
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => forall_transfer fun C => forall_transfer fun C' => ?_
  try beta_reduce
  rewrite [is_stable_eq_up C', is_frame_eq_up C', det_degree_eq_up C', nu_eq_up C, tau_eq_up C, smooth_curve_genus_eq_up_genus C, node_sum_eq_ref]
  exact Iff.rfl

theorem computable_bounds_iff : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds ↔ bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.computable_function_arithmetic := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.computable_function_arithmetic
  refine exists_congr fun A => and_congr Iff.rfl ?_
  exact forall₄_congr fun g d n ε => imp_congr Iff.rfl (imp_congr Iff.rfl (bounds_with_iff g d ε _))

theorem section_identities_iff : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities ↔ bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.good_section_axioms := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.good_section_axioms BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.dvr_smooth_pullback_predicate
  refine forall₃_congr fun E _ _ => forall_transfer fun C => ?_
  try beta_reduce
  rewrite [is_model_eq_up C]
  exact Iff.rfl

theorem degree_identities_iff : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities ↔ bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.height_comparison_axioms := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.height_comparison_axioms BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.dvr_smooth_pullback_predicate
  refine forall₃_congr fun E _ _ => forall_transfer fun C => ?_
  try beta_reduce
  rewrite [is_model_eq_up C, is_frame_eq_up C, det_degree_eq_up C, wedge_norm_eq_up C, integral_eq_up C, smooth_curve_mass_eq_up_mass C]
  exact Iff.rfl

theorem node_identities_iff : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities ↔ bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.derivation_existence_conjecture := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.derivation_existence_conjecture
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => forall_transfer fun C => ?_
  try beta_reduce
  rewrite [is_model_eq_up C]
  exact Iff.rfl

theorem parshin_rank_eq_iff_opaque : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq ↔ bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.genus_rank_formula := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.genus_rank_formula BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.holds_for_all_ultraproducts
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => forall_transfer fun C => forall_transfer fun C' => ?_
  try beta_reduce
  rewrite [is_model_eq_up C', smooth_curve_genus_eq_up_genus C]
  exact Iff.rfl

theorem parshin_fibre_identities_iff_opaque : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities ↔ bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.pullback_proper_flat_smooth_char := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.pullback_proper_flat_smooth_char
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => forall_transfer fun C => ?_
  try beta_reduce
  rewrite [is_model_eq_up C]
  exact Iff.rfl

theorem parshin_global_model_iff_opaque : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel ↔ bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.high_dimensional_fiber_existence := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.high_dimensional_fiber_existence
  refine exists_transfer fun C => ?_
  try beta_reduce
  rewrite [is_stable_eq_up C, smooth_curve_genus_eq_up_genus C]
  exact Iff.rfl

theorem iff : BogomolovMiyaokaYau.Statement ↔
    bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.computable_function_arithmetic ∧
    bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.good_section_axioms ∧
    bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.height_comparison_axioms ∧
    bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.derivation_existence_conjecture ∧
    bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.genus_rank_formula ∧
    bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.pullback_proper_flat_smooth_char ∧
    bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.high_dimensional_fiber_existence :=
  and_congr computable_bounds_iff <|
  and_congr section_identities_iff <|
  and_congr degree_identities_iff <|
  and_congr node_identities_iff <|
  and_congr parshin_rank_eq_iff_opaque <|
  and_congr parshin_fibre_identities_iff_opaque <|
  parshin_global_model_iff_opaque

end smooth_curve_field_eqs

end

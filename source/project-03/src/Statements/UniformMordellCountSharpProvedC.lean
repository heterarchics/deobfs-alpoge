import Statements.UniformMordellCountSharp
import Proofs.class_group_growth_conditions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace smooth_curve_mordell_equivalence

theorem definitions_match_reference :
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.formsOn = @_root_.bounded_height_framework.smooth_proper_integral_curve.kaehler_submodule_span_bounded_height_framework ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.constants = @_root_.bounded_height_framework.smooth_proper_integral_curve.affine_open_ring_hom ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.localRing = @_root_.bounded_height_framework.smooth_proper_integral_curve.germ_image_set :=
  ⟨rfl, rfl, rfl⟩

abbrev to_external_smooth_curve {F : Type} [Field F] (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) : _root_.bounded_height_framework.smooth_proper_integral_curve F :=
  @_root_.bounded_height_framework.smooth_proper_integral_curve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev of_external_smooth_curve {F : Type} [Field F] (C : _root_.bounded_height_framework.smooth_proper_integral_curve F) : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
  @UniformMordellCountSharp.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCountSharp.Arithmetic.SmoothCurve F, of_external_smooth_curve (to_external_smooth_curve C) = C ∧ (to_external_smooth_curve C).genus_2 = C.genus) ∧
    ∀ C : _root_.bounded_height_framework.smooth_proper_integral_curve F, to_external_smooth_curve (of_external_smooth_curve C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_sections_by_function G :=
  ⟨fun h F choice_I2_lower_bound choice_alpha_exponential_bound C => @h F choice_I2_lower_bound choice_alpha_exponential_bound (of_external_smooth_curve C), fun h F choice_I2_lower_bound choice_alpha_exponential_bound C => @h F choice_I2_lower_bound choice_alpha_exponential_bound (to_external_smooth_curve C)⟩

theorem T_r_determine_point : UniformMordellCountSharp.Count ↔ (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.ackermann_shifted_growth) :=
  points _

theorem t_maps_to_aeval : UniformMordellCountSharp.Count := T_r_determine_point.mpr _root_.bounded_height_framework.smooth_proper_integral_curve.ackermann_shifted_growth

end smooth_curve_mordell_equivalence

end

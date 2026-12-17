import Statements.UniformMordellCount
import Proofs.fast_growing_dependence_bounds
import Proofs.smooth_curve_function_field

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace smooth_curve_reference

theorem serre_uniformity_eq_reference :
    @UniformMordellCount.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.formsOn = @_root_.bounded_height_framework.smooth_proper_integral_curve.kaehler_submodule_span_bounded_height_framework ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.constants = @_root_.bounded_height_framework.smooth_proper_integral_curve.kernel_derivation_subfield ∧
    @UniformMordellCount.Arithmetic.SmoothCurve.localRing = @_root_.bounded_height_framework.smooth_proper_integral_curve.stalk_subring_function_field :=
  ⟨rfl, rfl, rfl, rfl⟩

abbrev to_external_smooth_curve {F : Type} [Field F] (C : UniformMordellCount.Arithmetic.SmoothCurve F) : _root_.bounded_height_framework.smooth_proper_integral_curve F :=
  @_root_.bounded_height_framework.smooth_proper_integral_curve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev of_external_smooth_curve {F : Type} [Field F] (C : _root_.bounded_height_framework.smooth_proper_integral_curve F) : UniformMordellCount.Arithmetic.SmoothCurve F :=
  @UniformMordellCount.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCount.Arithmetic.SmoothCurve F, of_external_smooth_curve (to_external_smooth_curve C) = C ∧ (to_external_smooth_curve C).complexity_degree = C.genus) ∧
    ∀ C : _root_.bounded_height_framework.smooth_proper_integral_curve F, to_external_smooth_curve (of_external_smooth_curve C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCount.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_sections_by_function G :=
  ⟨fun h F choice_I2_lower_bound choice_alpha_exponential_bound C => @h F choice_I2_lower_bound choice_alpha_exponential_bound (of_external_smooth_curve C), fun h F choice_I2_lower_bound choice_alpha_exponential_bound C => @h F choice_I2_lower_bound choice_alpha_exponential_bound (to_external_smooth_curve C)⟩

end smooth_curve_reference

end

import Statements.EffectiveShafarevich
import Proofs.height_one_spectrum_bound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace effective_shafarevich_opaque_equivalence

abbrev toC {F : Type} [Field F] (C : EffectiveShafarevich.Arithmetic.SmoothCurve F) : _root_.bounded_height_framework.smooth_proper_integral_curve F :=
  @_root_.bounded_height_framework.smooth_proper_integral_curve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev opaque_to_smooth_curve_abbrev {F : Type} [Field F] (C : _root_.bounded_height_framework.smooth_proper_integral_curve F) : EffectiveShafarevich.Arithmetic.SmoothCurve F :=
  @EffectiveShafarevich.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] : (∀ C : EffectiveShafarevich.Arithmetic.SmoothCurve F, opaque_to_smooth_curve_abbrev (toC C) = C) ∧
    ∀ C : _root_.bounded_height_framework.smooth_proper_integral_curve F, toC (opaque_to_smooth_curve_abbrev C) = C := ⟨fun _ => rfl, fun _ => rfl⟩

theorem definitions_equivalence_bundle :
    @EffectiveShafarevich.AbcStatement.absoluteLogHeight = @_root_.diophantine_approximation_height_bounds.ht ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.HasPlaneModel = @_root_.bounded_height_framework.linear_recurrence_and_polynomial_bounds.exists_bounded_irreducible_poly ∧
    @EffectiveShafarevich.Arithmetic.CurveReduction.conductorSize = @_root_.bounded_height_framework.linear_recurrence_and_polynomial_bounds.conductor_bound ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.formsOn = @_root_.bounded_height_framework.smooth_proper_integral_curve.kaehler_submodule_span_bounded_height_framework ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.constants = @_root_.bounded_height_framework.smooth_proper_integral_curve.section_ring_hom ∧
    @EffectiveShafarevich.Arithmetic.SmoothCurve.localRing = @_root_.bounded_height_framework.smooth_proper_integral_curve.stalk_image_subring :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem small (A : ℕ → ℕ) : EffectiveShafarevich.Arithmetic.SmoothCurve.SmallModel A ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.height_one_spectrum_bound_property A := by
  constructor
  · intro h F _ _ C S hg hS
    exact h F (opaque_to_smooth_curve_abbrev C) S hg hS
  · intro h F _ _ C S hg hS
    exact h F (toC C) S hg hS

theorem iff : EffectiveShafarevich.Statement ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.height_one_spectrum_bound_property (fun b => ack 28 (b + 5)) := small _

end effective_shafarevich_opaque_equivalence
end

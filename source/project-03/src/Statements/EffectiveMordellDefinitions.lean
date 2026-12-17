import Statements.EffectiveMordell
import Proofs.diophantine_height_bounds_5
import Proofs.smooth_curve_function_field

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace effective_mordell_plane_curve_equivalence

theorem definitions_match_reference :
    @EffectiveMordell.AbcStatement.absoluteLogHeight = @_root_.diophantine_approximation_height_bounds.ht ∧
    @EffectiveMordell.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.bounded_height_framework.height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Place = @_root_.bounded_height_framework.height_bound_transcendence.theory_with_continuous_lub ∧
    @EffectiveMordell.Arithmetic.PlaneModel.Genus = @_root_.bounded_height_framework.height_bound_transcendence.integral_covering_and_lifting ∧
    @EffectiveMordell.Arithmetic.PlaneModel.HasLargeHeight = @_root_.bounded_height_framework.height_bound_transcendence.good_polynomial_height_bound_transcendence ∧
    @EffectiveMordell.Arithmetic.CurveHeights.Plane = @_root_.bounded_height_framework.counting_degree_bounds.integral_data ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.formsOn = @_root_.bounded_height_framework.smooth_proper_integral_curve.kaehler_submodule_span_bounded_height_framework ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.constants = @_root_.bounded_height_framework.smooth_proper_integral_curve.affine_open_ring_hom ∧
    @EffectiveMordell.Arithmetic.SmoothCurve.localRing = @_root_.bounded_height_framework.smooth_proper_integral_curve.germ_image_set :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev to_external_smooth_curve {F : Type} [Field F] (C : EffectiveMordell.Arithmetic.SmoothCurve F) : _root_.bounded_height_framework.smooth_proper_integral_curve F :=
  @_root_.bounded_height_framework.smooth_proper_integral_curve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev of_external_smooth_curve {F : Type} [Field F] (C : _root_.bounded_height_framework.smooth_proper_integral_curve F) : EffectiveMordell.Arithmetic.SmoothCurve F :=
  @EffectiveMordell.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : EffectiveMordell.Arithmetic.SmoothCurve F, of_external_smooth_curve (to_external_smooth_curve C) = C ∧ (to_external_smooth_curve C).genus_2 = C.genus) ∧
    ∀ C : _root_.bounded_height_framework.smooth_proper_integral_curve F, to_external_smooth_curve (of_external_smooth_curve C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

open MvPolynomial IntermediateField bounded_height_framework.height_bound_transcendence in
theorem model (G : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) :
    (∃ (C : EffectiveMordell.Arithmetic.SmoothCurve algebraic_closure_Q_galois_stabilizer_arithmetic) (x y : C.field),
      Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic x ∧ algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus) ↔
    ∃ (C : _root_.bounded_height_framework.smooth_proper_integral_curve algebraic_closure_Q_galois_stabilizer_arithmetic) (x y : C.field),
      Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic x ∧ algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus_2 :=
  ⟨fun ⟨C, x, y, h⟩ => ⟨to_external_smooth_curve C, x, y, h⟩, fun ⟨C, x, y, h⟩ => ⟨of_external_smooth_curve C, x, y, h⟩⟩

theorem row (h : EffectiveMordell.Statement) : EffectiveMordell.JointStatement :=
  fun d δ K choice_I2_lower_bound choice_alpha_exponential_bound i G H hd hδ hG => @h.1 d δ K choice_I2_lower_bound choice_alpha_exponential_bound i G H hd hδ ((h.2 _).2 hG)

end effective_mordell_plane_curve_equivalence

end

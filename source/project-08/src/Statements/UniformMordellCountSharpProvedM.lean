import Statements.UniformMordellCountSharp
import Proofs.ackermann_section_bound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace smooth_curve_external_bridge

theorem serre_uniformity_eq_reference :
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.formsOn = @_root_.bounded_height_framework.smooth_proper_integral_curve.kaehler_submodule_span_bounded_height_framework ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.constants = @_root_.bounded_height_framework.smooth_proper_integral_curve.kernel_derivation_subfield ∧
    @UniformMordellCountSharp.Arithmetic.SmoothCurve.localRing = @_root_.bounded_height_framework.smooth_proper_integral_curve.stalk_subring_function_field :=
  ⟨rfl, rfl, rfl⟩

abbrev to_external_smooth_curve {F : Type} [Field F] (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F) : _root_.bounded_height_framework.smooth_proper_integral_curve F :=
  @_root_.bounded_height_framework.smooth_proper_integral_curve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev of_external_smooth_curve {F : Type} [Field F] (C : _root_.bounded_height_framework.smooth_proper_integral_curve F) : UniformMordellCountSharp.Arithmetic.SmoothCurve F :=
  @UniformMordellCountSharp.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem inverse {F : Type} [Field F] :
    (∀ C : UniformMordellCountSharp.Arithmetic.SmoothCurve F, of_external_smooth_curve (to_external_smooth_curve C) = C ∧ (to_external_smooth_curve C).complexity_degree = C.genus) ∧
    ∀ C : _root_.bounded_height_framework.smooth_proper_integral_curve F, to_external_smooth_curve (of_external_smooth_curve C) = C :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem points (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformPoints G ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_sections_by_function G :=
  ⟨fun h F choice_I2_lower_bound choice_alpha_exponential_bound C => @h F choice_I2_lower_bound choice_alpha_exponential_bound (of_external_smooth_curve C), fun h F choice_I2_lower_bound choice_alpha_exponential_bound C => @h F choice_I2_lower_bound choice_alpha_exponential_bound (to_external_smooth_curve C)⟩

theorem feasible_set_def :
    @UniformMordellCountSharp.AbcStatement.absoluteLogHeight = @_root_.diophantine_approximation_height_bounds.ht ∧
    @UniformMordellCountSharp.Corollaries.Curves.DegreeLe = @_root_.valuation_height_bounds_4.heights_valuations_kahler.bounded_bivariate_polynomial ∧
    @UniformMordellCountSharp.Corollaries.Curves.height = @_root_.valuation_height_bounds_4.heights_valuations_kahler.bounded_level_bound ∧
    @UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound = @_root_.bounded_height_framework.iterated_ackermann_composite_2.ackermann_18_shifted :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem J_delta_satisfy {k K : Type} [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K) :
    UniformMordellCountSharp.Corollaries.Curves.IsModel G t y ↔ _root_.valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full G t y :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem model (G : ℕ → ℕ) :
    UniformMordellCountSharp.Arithmetic.SmoothCurve.UniformModel G ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_degree_polynomial_existence_field_extension_valuation G :=
  ⟨fun h F choice_I2_lower_bound choice_alpha_exponential_bound C hg hc =>
    (@h F choice_I2_lower_bound choice_alpha_exponential_bound (of_external_smooth_curve C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (J_delta_satisfy P t y).mp c.1, c.2⟩,
   fun h F choice_I2_lower_bound choice_alpha_exponential_bound C hg hc =>
    (@h F choice_I2_lower_bound choice_alpha_exponential_bound (to_external_smooth_curve C) hg hc).elim fun P a => a.elim fun t b => b.elim fun y c =>
      ⟨P, t, y, (J_delta_satisfy P t y).mpr c.1, c.2⟩⟩

theorem model_iff_type_of : UniformMordellCountSharp.Model ↔ (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.bounded_degree_polynomial_via_ackermann_18) := by
  unfold UniformMordellCountSharp.Model
  rw [feasible_set_def.2.2.2]
  exact model _

theorem main_gen_properties : UniformMordellCountSharp.Model := model_iff_type_of.mpr _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_degree_polynomial_via_ackermann_18

end smooth_curve_external_bridge

end

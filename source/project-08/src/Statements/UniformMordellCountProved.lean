import Statements.UniformMordellCountDefinitions
import Proofs.ackermann_section_bound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace uniform_mordell

theorem bound : @UniformMordellCount.Arithmetic.CurveBounds.degreeBound = @_root_.bounded_height_framework.iterated_ackermann_composite_2.iterated_ackermann_composite_iterated_ackermann_composite_3 := rfl

theorem model_iff_type_of : UniformMordellCount.Statement ↔ (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.bounded_sections_via_iterated_ackermann) := by
  unfold UniformMordellCount.Statement
  rw [bound]
  exact smooth_curve_reference.points _

theorem main_gen_properties : UniformMordellCount.Statement := model_iff_type_of.mpr _root_.bounded_height_framework.smooth_proper_integral_curve.bounded_sections_via_iterated_ackermann

end uniform_mordell

end

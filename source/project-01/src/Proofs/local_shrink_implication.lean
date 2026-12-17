import Mathlib
import Proofs.bounded_homogeneous_matrix_bounds
set_option autoImplicit false

namespace matrix_quadratic_form_bounds

theorem chained_implication_via_local_shrink : chained_implication_b := by
  intro h_exists_base h_nonvanishing_frame intro_hypothesis_7 g
  obtain ⟨c, hc, homogeneous_component_preserved_under_move⟩ := h_nonvanishing_frame g
  obtain ⟨c', η, hc', h_bound_94, hη, ball_bounded_prop⟩ := intro_hypothesis_7 g c hc
  obtain ⟨M₀, h_continuous_bound, h_pos_zero_two⟩ := h_exists_base g c' hc'
  refine ⟨M₀, h_continuous_bound, fun M hM hdvd => ?_⟩
  obtain ⟨h4, 𝒯, hbase⟩ := h_pos_zero_two M hM hdvd
  exact ⟨𝒯, hM, h4, c, c', η, hc', h_bound_94, hη, homogeneous_component_preserved_under_move, ball_bounded_prop, hbase⟩

end matrix_quadratic_form_bounds

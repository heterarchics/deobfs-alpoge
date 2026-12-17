import Proofs.derivation_quadratic_form
import Proofs.poly_bound_derivations

namespace derivation_frame_existence

theorem main_result_174 : local_extension_map := by
  intro k A ι _ _ _ _ _ y D t
  obtain ⟨c, B, e_base_sequence, d⟩ := poly_bound_derivation_growth.all D t
  refine ⟨c, 2 * B * (c + 1), by positivity, fun φ R r l => poly_bound_derivation_growth.existence_of_local_analytic_family (by positivity) φ fun a => ?_⟩
  obtain ⟨e, b, h⟩ := poly_bound_derivation_growth.ex t a
  exact h.G_sum e_base_sequence d φ r l

end derivation_frame_existence

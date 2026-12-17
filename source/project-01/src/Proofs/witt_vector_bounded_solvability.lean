module
public import Proofs.bounded_degree_witness
public import Proofs.nilpotent_poly_divisibility

@[expose] public section

namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration
open Polynomial

theorem witt_vector_main_result_bounded_solvability_iteration : monic_divisibility_iff := by
  intro R _ _ W f hW
  refine ⟨nilpotent_and_divisibility.polynomial_divisibility_from_roots hW, fun h K _ _ ϑ h_threshold_pos => ?_⟩
  rw [modByMonic_eq_zero_iff_dvd hW] at h
  obtain ⟨q, hq⟩ := h
  have h2 : aeval ϑ f ^ W.natDegree = 0 := by
    rw [← map_pow, hq, map_mul, h_threshold_pos, zero_mul]
  exact pow_eq_zero_iff'.mp h2 |>.1

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.bounded_solvability_iteration

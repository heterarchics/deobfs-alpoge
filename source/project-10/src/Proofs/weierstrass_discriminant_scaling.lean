module
public import Proofs.elliptic_curve_height_2

public section

namespace valuation_height_bounds_4

private lemma disc_scaled_by_d (A B u : ℤ) :
    elliptic_curve_discriminant (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * elliptic_curve_discriminant A B := by
  unfold elliptic_curve_discriminant
  ring

theorem minimal_model_main_result : iso_and_minimal_imply_bounded_order := by
  intro h_left_kernel_4 h_nonvanishing_frame homog_poly_span_dim
  obtain ⟨N, hN⟩ := homog_poly_span_dim
  refine ⟨N, fun A B hD P hP => ?_⟩
  obtain ⟨A', B', u, hu, h_decomp_eq, rfl, rfl⟩ := h_nonvanishing_frame A B hD
  have hD' : elliptic_curve_discriminant A' B' ≠ 0 := by
    intro h
    apply hD
    rw [disc_scaled_by_d, h, mul_zero]
  obtain ⟨e⟩ := h_left_kernel_4 A' B' u hu hD'
  have witness_exists_2 := e.symm.addOrderOf_eq P
  rw [← witness_exists_2]
  exact hN A' B' hD' h_decomp_eq _ (addOrderOf_pos_iff.mp (witness_exists_2 ▸ hP.addOrderOf_pos))

end valuation_height_bounds_4

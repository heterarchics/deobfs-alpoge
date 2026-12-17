module

public import Proofs.height_discriminant_bounds_3

@[expose] public section

namespace valuation_height_bounds_4

private lemma gcd_mul_pow_scaling (A B u : ℤ) :
    elliptic_curve_discriminant (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * elliptic_curve_discriminant A B := by
  unfold elliptic_curve_discriminant
  ring

theorem main_result_torsion_order_bounded : conclusion_prop_c := by
  intro N h_left_kernel_3 h_nonvanishing_frame homog_poly_span_dim A B hD P hP
  obtain ⟨A', B', u, hu, h_decomp_eq, rfl, rfl⟩ := h_nonvanishing_frame A B hD
  have hD' : elliptic_curve_discriminant A' B' ≠ 0 := by
    intro h
    apply hD
    rw [gcd_mul_pow_scaling, h, mul_zero]
  obtain ⟨e⟩ := h_left_kernel_3 A' B' u hu hD'
  have witness_exists_3 : addOrderOf (e.symm P) = addOrderOf P :=
    addOrderOf_injective e.symm.toAddMonoidHom e.symm.injective P
  have evaluate_at_onepoint : IsOfFinAddOrder (e.symm P) := by
    rw [← addOrderOf_pos_iff, witness_exists_3]
    exact addOrderOf_pos_iff.mpr hP
  rw [← witness_exists_3]
  exact homog_poly_span_dim A' B' hD' h_decomp_eq (e.symm P) evaluate_at_onepoint

end valuation_height_bounds_4

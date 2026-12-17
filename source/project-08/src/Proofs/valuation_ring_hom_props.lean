module
public import Proofs.derivation_matrix_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open bounded_height_framework.V

private lemma valuation_preserves_zero_heights_valuations_kahler {L F : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F) : z.val 0 = 0 := by
  rw [valuation_data_diophantine_approximation_framework_2.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private lemma valuation_preserves_one_heights_valuations_kahler_4 {L F : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F) : z.val 1 = 1 := by
  rw [valuation_data_diophantine_approximation_framework_2.val, dite_eq_left z.A.one_mem]
  exact map_one z.φ

private lemma val_mul_on_A_heights_valuations_kahler {L F : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F) {a b : L} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [valuation_data_diophantine_approximation_framework_2.val, valuation_data_diophantine_approximation_framework_2.val, valuation_data_diophantine_approximation_framework_2.val, dite_eq_left ha, dite_eq_left hb,
    dite_eq_left (z.A.mul_mem ha hb), ← map_mul]
  rfl

private lemma valuation_preserves_inverse_heights_valuations_kahler {L F : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F) {a : L} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero, valuation_preserves_zero_heights_valuations_kahler, inv_zero]
  · have hmul : z.val a * z.val a⁻¹ = 1 := by
      rw [← val_mul_on_A_heights_valuations_kahler z ha hi, mul_inv_cancel₀ h0, valuation_preserves_one_heights_valuations_kahler_4]
    exact eq_inv_of_mul_eq_one_right hmul

theorem derivation_matrix_determinant_identity_heights_valuations_kahler_3 : derivation_matrix_determinant_identity_heights_valuations_kahler_2 := by
  intro k L F M _ _ _ _ _ _ D Ξ z a hT hmem hA
  obtain ⟨r, hr, hD⟩ := hT
  let _ : LinearOrder M := LinearOrder.lift' r hr
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Matrix.of_apply, div_eq_mul_inv, div_eq_mul_inv,
      val_mul_on_A_heights_valuations_kahler z ((hA i).2.2 i) (hA i).2.1,
      valuation_preserves_inverse_heights_valuations_kahler z (hA i).1 (hA i).2.1]
  · intro s i hlt
    have house_zero_eq_zero_house_function_and_theta_polynomials : D s (a i) = 0 := (hD i (a i) (hmem i)).2 s hlt
    rw [Matrix.of_apply, house_zero_eq_zero_house_function_and_theta_polynomials, valuation_preserves_zero_heights_valuations_kahler, zero_div]

end valuation_height_bounds_4.heights_valuations_kahler

import Proofs.witt_vector_poly_system
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
theorem arithmetic_bound_eighth_power (S a b c e g : ℕ) (hS : 10 ≤ S) (ha : a ≤ S) (hbc : b + c ≤ S)
    (sum_le_s : e + g + c + 2 ≤ S) :
    a * (b + c) + 4 * (e + g + c + 2) ≤ S ^ 8 / 2 ∧ 2 * (S ^ 8 / 2) ≤ S ^ 8 := by
  refine ⟨?_, Nat.mul_div_le (S ^ 8) 2⟩
  rw [Nat.le_div_iff_mul_le two_pos]
  have h1 : a * (b + c) ≤ S * S := Nat.mul_le_mul ha hbc
  have h4 : 4 * S ≤ S * S := Nat.mul_le_mul_right S (by omega)
  have reduction_coordinate_height_dichotomy : 4 ≤ S ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hS 6)
  have z_sub_x_ne_zero : S * S * 4 ≤ S ^ 8 := by
    calc S * S * 4 ≤ S * S * S ^ 6 := Nat.mul_le_mul_left _ reduction_coordinate_height_dichotomy
      _ = S ^ 8 := by ring
  omega

theorem witt_vector_identity_proof : parameter_bound_statement := by
  intro N q d t u _ _
  simp only [half_of_bound, grand_bound_to_the_eighth]
  refine arithmetic_bound_eighth_power _ _ _ _ _ _ ?_ ?_ ?_ ?_ <;> omega

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds

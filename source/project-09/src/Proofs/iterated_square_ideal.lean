import Proofs.growth_tower_bounds
import Proofs.empty_vars_polynomial_base
import Proofs.degree_zero_homogeneous
import Proofs.homogeneous_ideal_membership
import Proofs.linear_substitution_homogeneity
import Proofs.poly_ideal_reduction
import Proofs.fin_succ_equiv_poly
import Proofs.sylvester_matrix_homogeneity
import Proofs.resultant_common_zero
import Proofs.linear_mv_polynomial
import Proofs.monic_homogeneous_division
import Proofs.homogeneous_poly_root_bound

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings

open MvPolynomial multivariate_ideal_membership

private def iterated_square_sum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | q + 1, m => iterated_square_sum q (m ^ 2) + m - 1

private theorem iterated_square_sum_pos : ∀ q m, 0 < m → 0 < iterated_square_sum q m
  | 0, _, _ => Nat.one_pos
  | q + 1, m, hm => by
    have := iterated_square_sum_pos q (m ^ 2) (pow_pos hm 2)
    simp only [iterated_square_sum]
    omega

private theorem iterated_square_sum_bound : ∀ q m, 0 < m → iterated_square_sum q m ≤ q * m ^ 2 ^ q + 1
  | 0, _, _ => by simp [iterated_square_sum]
  | q + 1, m, hm => by
    have ih := iterated_square_sum_bound q (m ^ 2) (pow_pos hm 2)
    have house_pow_le_pow_house : (m ^ 2) ^ 2 ^ q = m ^ 2 ^ (q + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    have hle : m ≤ m ^ 2 ^ (q + 1) := Nat.le_self_pow (pow_ne_zero _ two_ne_zero) m
    rw [house_pow_le_pow_house] at ih
    simp only [iterated_square_sum]
    rw [add_mul, one_mul]
    omega

private theorem iterated_square_sum_divisibility : ∀ q m, 0 < m → ideal_membership_property q m (iterated_square_sum q m)
  | 0, m, _ => opaque_multivariate_polynomial_base_case m
  | q + 1, m, hm =>
    reduce_q_plus_one_to_q_ideal_membership main_result_3 q m _
      (main_induction_step_instance finsupp_ideal_wrapper resultant_ideal_membership_consequence sylvester_module_assembly resultant_common_zero_placeholder linear_polynomial_bundle division_with_remainder_for_multivariate_polynomials q m _ hm
        (iterated_square_sum_pos q (m ^ 2) (pow_pos hm 2)) (iterated_square_sum_divisibility q (m ^ 2) (pow_pos hm 2)))

theorem homogeneous_ideal_membership_main : homogeneous_ideal_membership_height_bound_growth_functions := by
  intro q m ι K _ _ _ f hf hz g hg
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases q with
    | zero => exact opaque_multivariate_polynomial_base_case 0 ι K f hf hz g (by simpa [power_tower_base] using hg)
    | succ q => exact homogeneous_degree_zero_is_constant_ref q _ ι K f hf hz g hg
  · exact finsupp_ideal_wrapper K q (iterated_square_sum q m) (power_tower_base q m) _ (iterated_square_sum_bound q m hm)
      (fun g' hg' => iterated_square_sum_divisibility q m hm ι K f hf hz g' hg') g hg

end bounded_height_framework.decomposition_data_divisor_weight_renamings

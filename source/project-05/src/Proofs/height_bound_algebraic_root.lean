module
public import Proofs.algebraic_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial diophantine_approximation_height_bounds

theorem height_bound_algebraic_root_algebraic_height_bounds_2_2 : height_bound_from_minimal_polynomial := by
  intro F L _ _ _ _ _ P n b ρ hP hn hb hρ
  set Q := P * C P.leadingCoeff⁻¹ with hQ
  have hmonic : Q.Monic := monic_mul_leadingCoeff_inv hP
  have bounded_integral_power_and_root : aeval ρ Q = 0 := by rw [hQ, map_mul, hρ, zero_mul]
  have corollary_Q : 0 ≤ b := (height_elem_nonneg _).trans (hb 0)
  have hcoeff (i : ℕ) : ht (Q.coeff i) ≤ 2 * b := by
    rw [hQ, coeff_mul_C]
    calc ht (P.coeff i * P.leadingCoeff⁻¹) ≤ ht (P.coeff i) + ht P.leadingCoeff⁻¹ := height_mul_le_add_height_bound_algebraic_independence _ _
      _ ≤ b + b := by rw [height_inv_eq_height_bound_algebraic_independence]; exact add_le_add (hb i) (hb _)
      _ = 2 * b := by ring
  have hsum : poly_height Q ≤ (n + 1) * (2 * b) := by
    calc poly_height Q ≤ ∑ _i ∈ Finset.range (Q.natDegree + 1), 2 * b :=
          Finset.sum_le_sum fun i _ ↦ hcoeff i
      _ = (Q.natDegree + 1) * (2 * b) := by simp
      _ ≤ (n + 1) * (2 * b) := by
          gcongr
          rw [hQ, natDegree_mul_leadingCoeff_inv _ hP]
          exact_mod_cast hn
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  calc ht ρ ≤ poly_height Q + Real.log 2 := height_of_algebraic_integer_bound_valuation_height_bounds_5 hmonic bounded_integral_power_and_root
    _ ≤ 2 * (n + 1) * b + 1 := by linarith

end valuation_height_bounds_4.algebraic_height_bounds

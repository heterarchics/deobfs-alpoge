module
public import Proofs.density_bound_content_one

@[expose] public section

namespace valuation_height_bounds_4

open Finset

private theorem squarefree_result_base_case_zero : squarefree_result_n_variables 0 := by
  intro F hF η _ δ hδ
  have hFc : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc0 : F.coeff 0 ≠ 0 := by
    intro h
    rw [hFc, h, map_zero, map_zero] at hF
    exact not_squarefree_zero hF
  refine ⟨(F.coeff 0).natAbs, 0, fun X _ a b _ => ?_⟩
  have h_factorization_7 : count_large_square_divisor F (F.coeff 0).natAbs a b = 0 := by
    classical
    unfold count_large_square_divisor
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, -, h_z_pow_eq, hdvd⟩
    rw [hFc, MvPolynomial.eval_C] at hdvd
    have h1 : (p : ℤ) ∣ F.coeff 0 := (dvd_pow_self _ two_ne_zero).trans hdvd
    have h2 := Int.natAbs_le_of_dvd_ne_zero h1 hc0
    rw [Int.natAbs_natCast] at h2
    omega
  rw [h_factorization_7, Nat.cast_zero]
  exact mul_nonneg hδ.le (Nat.cast_nonneg _)

theorem squarefree_result_induction_step_valuation_height_bounds_5_3 : squarefree_result_by_induction := by
  intro reduce_polynomial_identity_to_S n
  induction n with
  | zero => exact squarefree_result_base_case_zero
  | succ n ih => exact reduce_polynomial_identity_to_S n ih

end valuation_height_bounds_4

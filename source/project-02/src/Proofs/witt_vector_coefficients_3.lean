module

public import Proofs.artin_hasse_witt_vectors

public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

private lemma witt_vector_pow_coeff_zero_witt_filtration_predicates (x : WittVector p k) (m : ℕ) : (x ^ m).coeff 0 = x.coeff 0 ^ m := by
  simpa using map_pow WittVector.constantCoeff x m

variable [CharP k p]

private lemma witt_vector_mul_coeff_one_polynomial_filtration_monotone_multiplicative_group (hW : witt_vector_coefficient_formulas_polynomial_filtration_monotone_multiplicative_group_2) (x y : WittVector p k) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [(hW p k x y).2, CharP.cast_eq_zero, zero_mul, zero_mul, add_zero]

private lemma witt_vector_ghost_additive (hW : witt_vector_coefficient_formulas_polynomial_filtration_monotone_multiplicative_group_2) {x y : WittVector p k} (hx : x.coeff 0 ≠ 0)
    (hy : y.coeff 0 ≠ 0) : witt_vector_tate_ratio p (x * y) = witt_vector_tate_ratio p x + witt_vector_tate_ratio p y := by
  simp only [witt_vector_tate_ratio, witt_vector_mul_coeff_one_polynomial_filtration_monotone_multiplicative_group hW, WittVector.mul_coeff_zero]
  field_simp
  ring

private lemma witt_vector_ghost_pow_linear (hW : witt_vector_coefficient_formulas_polynomial_filtration_monotone_multiplicative_group_2) {x : WittVector p k} (hx : x.coeff 0 ≠ 0) (m : ℕ) :
    witt_vector_tate_ratio p (x ^ m) = m * witt_vector_tate_ratio p x := by
  induction m with
  | zero => simp [witt_vector_tate_ratio]
  | succ m ih =>
    rw [pow_succ, witt_vector_ghost_additive hW (by rw [witt_vector_pow_coeff_zero_witt_filtration_predicates]; exact pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem unit_factorization_from_coefficient_formulas_polynomial_filtration_monotone_multiplicative_group_3 : unit_factorization_from_coefficient_formulas_polynomial_filtration_monotone_multiplicative_group_2 := by
  intro hW p _ k _ _ u y y' ρ m n hu hρ hy
  have hy₀ : y.coeff 0 * y'.coeff 0 = u.coeff 0 := by rw [← WittVector.mul_coeff_zero, hy]
  have hy0 : y.coeff 0 ≠ 0 := left_ne_zero_of_mul (hy₀ ▸ hu)
  have h_y_ne_zero : y'.coeff 0 ≠ 0 := right_ne_zero_of_mul (hy₀ ▸ hu)
  have h_q_pow_le_rho : ρ.coeff 0 * u.coeff 0 ^ m = u.coeff 0 ^ n * y.coeff 0 := by
    rw [← witt_vector_pow_coeff_zero_witt_filtration_predicates, ← witt_vector_pow_coeff_zero_witt_filtration_predicates, ← WittVector.mul_coeff_zero,
      ← WittVector.mul_coeff_zero, hρ]
  have h_delta_bound_3 : ρ.coeff 0 ≠ 0 := by
    rintro h
    rw [h, zero_mul] at h_q_pow_le_rho
    exact mul_ne_zero (pow_ne_zero _ hu) hy0 h_q_pow_le_rho.symm
  have hL := congrArg (witt_vector_tate_ratio p) hρ
  rw [witt_vector_ghost_additive hW h_delta_bound_3 (by rw [witt_vector_pow_coeff_zero_witt_filtration_predicates]; exact pow_ne_zero _ hu),
    witt_vector_ghost_additive hW (by rw [witt_vector_pow_coeff_zero_witt_filtration_predicates]; exact pow_ne_zero _ hu) hy0,
    witt_vector_ghost_pow_linear hW hu, witt_vector_ghost_pow_linear hW hu] at hL
  have h_ceil_bound : witt_vector_tate_ratio p ρ = (n - m) * witt_vector_tate_ratio p u + witt_vector_tate_ratio p y := by linear_combination hL
  rw [h_ceil_bound]
  simp only [witt_vector_tate_ratio]
  rw [← hy₀]
  field_simp
  ring

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.tree_data_witt_verschiebung_filtration_2

import Proofs.diophantine_height_bounds_4
import Proofs.height_house_sum_bounds
import Proofs.homogenize_irreducibility
import Proofs.homogenization_derivative

namespace bounded_height_framework.diophantine_height_bounds
open D Polynomial

private theorem nonzero_poly_has_nonzero_eval_at_naturals {F : Type} [Field F] [CharZero F] {f : F[X]} (hf : f ≠ 0) :
    ∃ j ≤ f.natDegree, f.eval (j : F) ≠ 0 := by
  by_contra! H
  apply hf
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (ι := Fin (f.natDegree + 1))
    (f := fun i => ((i : ℕ) : F)) (fun i k hik => Fin.ext (Nat.cast_injective hik))
    (fun i => H i (Nat.lt_succ_iff.mp i.2)) ?_
  simp

theorem shifted_sequence_squarefree_height_bound : D.squarefree_height_bound_condition (fun _ m => m + 2) := by
  intro N m a F _ _ hN ha hm f hf hfm
  have rational_in_zmultiples_implies_zero : f ≠ 0 := hf.ne_zero
  have imaginary_part_inequality : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at ha
    · exact h
  have hN1 : 1 ≤ N := by omega
  have haN : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have total_coeff_degree : f.natDegree = a * N ∨ f.natDegree + 1 = a * N := by rw [hfm]; exact hm
  have hle : f.natDegree ≤ a * N := by omega
  obtain ⟨j, hj, h_filter_cond⟩ := nonzero_poly_has_nonzero_eval_at_naturals rational_in_zmultiples_implies_zero
  refine ⟨monic_poly_from_homogenize f (a * N) N, 1, (j : F), 0, ⟨imaginary_part_inequality, hN, aux_poly_is_monic f hN1,
    MvPolynomial.isHomogeneous_zero _ _ _, irreducible_map_of_squarefree hf hN1 total_coeff_degree haN, fun h h1 h2 => ?_⟩,
    ?_, fun s t hst => ?_⟩
  · rw [common_factor_total_degree_zero hf hN1 total_coeff_degree h_filter_cond h1 h2, zero_add]
    have h3 : 3 * N ≤ a * (N - 1) * N := Nat.mul_le_mul_right N ha
    have h4 : a * N * (N - 1) = a * (N - 1) * N := by ring
    omega
  · have hG := aux_poly_val_bound (N := N) hle hN1
    have hU : 0 ≤ height_of_univariate_polynomial f := Finset.sum_nonneg fun _ _ =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have h1 : diophantine_approximation_height_bounds.ht (1 : F) = 0 := by simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_one]
    have h0 : height_of_mv_polynomial (0 : analytic_growth_bounds F) = 0 := by simp [height_of_mv_polynomial]
    have hj' : diophantine_approximation_height_bounds.ht (j : F) ≤ m := by
      have h := bounded_height_framework.D.approximation_condition_weighted_triple_approximation.height_add_nat_le (0 : F) j
      rw [zero_add, show diophantine_approximation_height_bounds.ht (0 : F) = 0 by simp [diophantine_approximation_height_bounds.ht, Height.logHeight₁_zero], zero_add] at h
      have hl : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast hfm ▸ hj
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    push_cast
    rw [h1, h0]
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hU]
  · rw [aux_poly_eval_identity hle, hst, sub_self]

end bounded_height_framework.diophantine_height_bounds

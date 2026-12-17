module
public import Proofs.witt_product_decomposition_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open Polynomial

private def bernstein_sum_polynomial (m : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (m + 1), bernsteinPolynomial ℝ (2 * m + 1) (m + 1 + i)

private theorem bernstein_sum_eval_identity (m : ℕ) (s : ℝ) :
    binomial_tail_sum_diophantine_approximation_bounds_3 (m + 1) s = (bernstein_sum_polynomial m).eval s := by
  rw [binomial_tail_sum_diophantine_approximation_bounds_3, bernstein_sum_polynomial, eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < m + 1 := Finset.mem_range.mp hi
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show m + 1 - 1 - i = 2 * m + 1 - (m + 1 + i) by omega]
  simp [bernsteinPolynomial]

private theorem derivative_of_eq_scaled_bernstein (m : ℕ) :
    derivative (bernstein_sum_polynomial m) = ((2 * m + 1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ (2 * m) m := by
  have h : ∀ i, derivative (bernsteinPolynomial ℝ (2 * m + 1) (m + 1 + i)) =
      ((2 * m + 1 : ℕ) : ℝ[X]) * (bernsteinPolynomial ℝ (2 * m) (m + i) -
        bernsteinPolynomial ℝ (2 * m) (m + (i + 1))) := by
    intro i
    rw [show m + 1 + i = m + i + 1 by omega, bernsteinPolynomial.derivative_succ,
      show 2 * m + 1 - 1 = 2 * m by omega, Nat.add_assoc m i 1]
  have hs := Finset.sum_range_sub' (fun i => bernsteinPolynomial ℝ (2 * m) (m + i)) (m + 1)
  rw [bernstein_sum_polynomial, derivative_sum, Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, hs,
    bernsteinPolynomial.eq_zero_of_lt ℝ (show 2 * m < m + (m + 1) by omega), add_zero,
    sub_zero]

private theorem derivative_of_monotone_on_half_interval (m : ℕ) :
    MonotoneOn (fun x => (derivative (bernstein_sum_polynomial m)).eval x) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have e : ∀ z : ℝ, (derivative (bernstein_sum_polynomial m)).eval z =
      ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) * (z * (1 - z)) ^ m := by
    intro z
    rw [derivative_of_eq_scaled_bernstein, bernsteinPolynomial, show 2 * m - m = m by omega]
    simp only [eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one, mul_pow]
    ring
  simp only [e]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ m) (by positivity)
  · nlinarith [hx.1, hx.2]
  · nlinarith [hx.1, hx.2, hy.1, hy.2]

private theorem succ_convex_on_half_interval (m : ℕ) : ConvexOn ℝ (Set.Icc 0 (1 / 2)) (binomial_tail_sum_diophantine_approximation_bounds_3 (m + 1)) := by
  have hf : binomial_tail_sum_diophantine_approximation_bounds_3 (m + 1) = fun s => (bernstein_sum_polynomial m).eval s := funext (bernstein_sum_eval_identity m)
  have hd :
      deriv (fun s => (bernstein_sum_polynomial m).eval s) = fun x => (derivative (bernstein_sum_polynomial m)).eval x :=
    funext fun x => Polynomial.deriv _
  rw [hf]
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (Polynomial.continuous _).continuousOn
    (Polynomial.differentiable _).differentiableOn ?_
  rw [interior_Icc, hd]
  exact (derivative_of_monotone_on_half_interval m).mono Set.Ioo_subset_Icc_self

private theorem succ_at_zero_is_zero (m : ℕ) : binomial_tail_sum_diophantine_approximation_bounds_3 (m + 1) 0 = 0 := by
  simp [binomial_tail_sum_diophantine_approximation_bounds_3]

theorem implies_diophantine_approximation_bounds_3 : subadditivity_bound_prop := by
  intro n c s hn hc0 hc1 hs0 hs1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (succ_convex_on_half_interval m).2 (show s ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨hs0, hs1⟩)
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) by norm_num) hc0 (sub_nonneg.2 hc1) (by ring)
  simpa [succ_at_zero_is_zero] using h

end bounded_height_framework.diophantine_approximation_bounds_2

end

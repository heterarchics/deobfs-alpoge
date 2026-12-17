import Mathlib

open Polynomial Finset

namespace bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.liouville_polynomial_growth.polynomial_derivative_finite_difference

def formal_derivative_coefficient_sum (p : Polynomial ℂ) (d j : ℕ) (r : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), if j < k then p.coeff k * r ^ (k - 1 - j) else 0

private theorem derivative_sum_rearrangement (p : Polynomial ℂ) (d : ℕ) (r s : ℂ) :
    ∑ j ∈ Finset.range d, formal_derivative_coefficient_sum p d j r * s ^ j =
      ∑ k ∈ Finset.range (d + 1), p.coeff k * ∑ j ∈ Finset.range k, s ^ j * r ^ (k - 1 - j) := by
  simp only [formal_derivative_coefficient_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have factorial_divisibility_preservation : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have weight_filter_eq : (Finset.range d).filter (fun j => j < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, weight_filter_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem finite_difference_formula {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r s : ℂ) :
    (s - r) * ∑ j ∈ Finset.range d, formal_derivative_coefficient_sum p d j r * s ^ j = p.eval s - p.eval r := by
  rw [derivative_sum_rearrangement, Finset.mul_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hp) s,
    eval_eq_sum_range' (Nat.lt_succ_of_le hp) r, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

theorem derivative_via_finite_difference {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r : ℂ) :
    ∑ j ∈ Finset.range d, formal_derivative_coefficient_sum p d j r * r ^ j = p.derivative.eval r := by
  rw [derivative_sum_rearrangement, derivative_eval,
    sum_over_range' p (fun n => by simp) (d + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have log_height_bound_2 : ∀ j ∈ Finset.range k, r ^ j * r ^ (k - 1 - j) = r ^ (k - 1) := by
    intro j hj
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hj
    omega
  rw [Finset.sum_congr rfl log_height_bound_2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem root_weighted_derivative_identity {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (kernel_nonzero : p ≠ 0) (v : ℂ → ℂ)
    {s : ℂ} (hs : p.IsRoot s) :
    ∑ j ∈ Finset.range d, (∑ r ∈ p.roots.toFinset, v r * formal_derivative_coefficient_sum p d j r) * s ^ j =
      v s * p.derivative.eval s := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have aeval_membership : s ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots kernel_nonzero).mpr hs)
  rw [Finset.sum_eq_single_of_mem s aeval_membership, derivative_via_finite_difference hp]
  intro r hr hrs
  have bounded_integral_power_and_root : p.IsRoot r := (mem_roots kernel_nonzero).mp (Multiset.mem_toFinset.mp hr)
  have house_zero_eq_zero_house_function_and_theta_polynomials := finite_difference_formula hp r s
  rw [hs.eq_zero, bounded_integral_power_and_root.eq_zero, sub_zero] at house_zero_eq_zero_house_function_and_theta_polynomials
  rw [(mul_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials).resolve_left (sub_ne_zero.mpr (Ne.symm hrs)), mul_zero]

end bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.liouville_polynomial_growth.polynomial_derivative_finite_difference

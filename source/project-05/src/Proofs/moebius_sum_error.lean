module
public import Proofs.squarefree_value_density_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

namespace moebius_function_bounds

theorem weight_kernel_upper_bound (hP : approximation_error_bound_squarefree_value_density_3) (f : ℤ[X]) (k X d : ℕ) (hd : 1 ≤ d) :
    |(ArithmeticFunction.moebius d : ℝ) * count_divisibility_in_range f (d ^ k) X -
        X * ((ArithmeticFunction.moebius d : ℝ) * count_roots_mod_n f (d ^ k) / (d : ℝ) ^ k)| ≤
      |(ArithmeticFunction.moebius d : ℝ)| * count_roots_mod_n f (d ^ k) := by
  have h := hP f (d ^ k) X (Nat.one_le_pow _ _ hd)
  push_cast at h
  have e : (ArithmeticFunction.moebius d : ℝ) * count_divisibility_in_range f (d ^ k) X -
        X * ((ArithmeticFunction.moebius d : ℝ) * count_roots_mod_n f (d ^ k) / (d : ℝ) ^ k) =
      (ArithmeticFunction.moebius d : ℝ) * ((count_divisibility_in_range f (d ^ k) X : ℝ) - X * count_roots_mod_n f (d ^ k) / (d : ℝ) ^ k) := by
    ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem moebius_abs_value (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| = if Squarefree d then 1 else 0 := by
  split_ifs with h
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

end moebius_function_bounds

open moebius_function_bounds in
theorem sum_approximation_error_from_bound (hP : approximation_error_bound_squarefree_value_density_3) : moebius_function_bounds := by
  intro f k Y X _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ) * count_divisibility_in_range f (d ^ k) X -
          X * ((ArithmeticFunction.moebius d : ℝ) * count_roots_mod_n f (d ^ k) / (d : ℝ) ^ k)|
      ≤ ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ)| * count_roots_mod_n f (d ^ k) :=
        Finset.sum_le_sum fun d hd => weight_kernel_upper_bound hP f k X d (Finset.mem_Icc.mp hd).1
    _ = ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (count_roots_mod_n f (d ^ k) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [moebius_abs_value]
        split_ifs <;> simp

end bounded_height_framework.squarefree_value_density_3

module
public import Mathlib

@[expose] public section

namespace bounded_height_framework.height_bound_implications.equal_sums_powers_main

def f_b_plus_one_sq (b : ℕ) : ℕ := 3 * (b + 1) ^ 2 + 1

def f_b_plus_two_sq (b : ℕ) : ℕ := 32 * (b + 2) ^ 2

def f_product_expr (b : ℕ) : ℕ := 27 * f_b_plus_one_sq b * b ^ 2 * f_b_plus_two_sq b

def f_b_plus_one_pow4 (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def f_b_plus_one_pow4_dup (b : ℕ) : ℕ := 4 * (b + 1) ^ 4

def f_combined_poly (b : ℕ) : ℕ := b * ((2 * f_product_expr b + f_b_plus_two_sq b + b + 3) * f_b_plus_one_pow4 b + 2)

def piecewise_bound_function_tower_exponent_height_bounds (b : ℕ) : ℕ := 2 ^ f_combined_poly b * b * (f_combined_poly b + f_b_plus_two_sq b) + f_b_plus_two_sq b

def f_two_pow_plus_one (b : ℕ) : ℕ := 2 ^ f_combined_poly b + 1

def f_param_mult (complex_valued_function : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := complex_valued_function b (f_two_pow_plus_one b) * (4 * piecewise_bound_function_tower_exponent_height_bounds b + 1)

def f_sum_with_param (complex_valued_function : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := piecewise_bound_function_tower_exponent_height_bounds b + f_param_mult complex_valued_function b

def f_large_sum (complex_valued_function : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  f_sum_with_param complex_valued_function b + 2 ^ (f_combined_poly b + 1) + f_product_expr b + 4 * piecewise_bound_function_tower_exponent_height_bounds b + b + 2 * f_b_plus_one_pow4 b + 1

def f_cubic_power (complex_valued_function : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := 3 * b * (2 * f_sum_with_param complex_valued_function b + 1) ^ b

def f_five_var_poly (b A l D₀ W : ℕ) : ℕ :=
  (b + 2) ^ ((b + 3) * (l + 2)) * (6 * b * (2 * A + 1) ^ b + 1) * (l + D₀ + W + A + b + 2) ^ 2

def f_total_bound (complex_valued_function : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + f_two_pow_plus_one b + 4 * piecewise_bound_function_tower_exponent_height_bounds b + f_large_sum complex_valued_function b + (4 * b + 2 + 3 * f_cubic_power complex_valued_function b) +
    f_five_var_poly b (f_sum_with_param complex_valued_function b) (f_combined_poly b) (f_product_expr b) (piecewise_bound_function_tower_exponent_height_bounds b)

def f_final_bound (complex_valued_function : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  f_total_bound complex_valued_function b + f_b_plus_one_pow4_dup b + 2 * f_sum_with_param complex_valued_function b + 2 * (f_product_expr b + piecewise_bound_function_tower_exponent_height_bounds b + f_sum_with_param complex_valued_function b * b ^ 2) + 1

end bounded_height_framework.height_bound_implications.equal_sums_powers_main

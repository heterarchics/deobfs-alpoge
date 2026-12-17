import Proofs.measurable_band_sets

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.E.pair_correlation_complexity

def base_exp_two_b_pow_b (b : ℕ) : ℝ := (2 * (b : ℝ)) ^ b
def linear_bound_13b_plus_1 (b : ℕ) : ℝ := 5 * (13 * (b : ℝ) + 1)
def combined_param (b : ℕ) : ℝ := base_exp_two_b_pow_b b * b
def scaled_exp_8b (b : ℕ) : ℝ := base_exp_two_b_pow_b b * (8 * b)
def scaled_exp_8b_alt (b : ℕ) : ℝ := 8 * b * base_exp_two_b_pow_b b
def bound_with_abs_C0 (b : ℕ) (C₀ : ℝ) : ℝ := scaled_exp_8b_alt b + |C₀| * (2 + scaled_exp_8b_alt b)
def bound_expr (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (combined_param b + (1 + combined_param b) * |C₀| + 10 * b)
def bound_expr_2 (b : ℕ) (C₀ : ℝ) : ℝ := 2 * (scaled_exp_8b b + 2 * |C₀| + 10 * b) + 2
def sum_of_bounds (b : ℕ) (C₀ : ℝ) : ℝ := bound_expr b C₀ + bound_expr_2 b C₀ + 2
def total_bound (b : ℕ) (C₀ : ℝ) : ℝ := sum_of_bounds b C₀ + 20 * b + scaled_exp_8b_alt b + bound_with_abs_C0 b C₀ + 4 * |C₀|
def total_bound_2 (b : ℕ) (C₀ : ℝ) : ℝ := sum_of_bounds b C₀ + 20 * b + bound_expr b C₀ + bound_with_abs_C0 b C₀
def max_bound_times_six (b : ℕ) : ℝ :=
  6 * max (max (max (total_bound b (linear_bound_13b_plus_1 b)) (total_bound_2 b (linear_bound_13b_plus_1 b))) (sum_of_bounds b (linear_bound_13b_plus_1 b))) (bound_expr b (linear_bound_13b_plus_1 b))

def epsilon_bound_pair_correlation_complexity (b k : ℕ) : ℝ := min 1 (min (1 / (100 * ((b : ℝ) + 1))) ((1 / (k : ℝ)) / (max_bound_times_six b * k + 1)))

def sigma_bound (b n : ℕ) (ε : ℝ) : ℝ :=
  4 * n * max 5 (Real.sqrt ((b + 2) * Real.log (1 / ε) + b * Real.log 3))
def delta_ratio_pair_correlation_complexity (b n : ℕ) (ε : ℝ) : ℝ := ε / sigma_bound b n ε
def gauss_product (b n : ℕ) (ε : ℝ) : ℝ :=
  (Real.exp (-(sigma_bound b n ε) ^ 2 / 2) / (2 * Real.pi * n)) ^ b * (ε * delta_ratio_pair_correlation_complexity b n ε) ^ b
def threshold_max_pair_correlation_complexity (b n : ℕ) (ε : ℝ) : ℝ :=
  max (5 * delta_ratio_pair_correlation_complexity b n ε) (Real.sqrt ((b * n : ℝ) / (ε ^ 2 * (gauss_product b n ε * (ε * delta_ratio_pair_correlation_complexity b n ε) ^ b))))
def scaled_product_pair_correlation_complexity (b n : ℕ) (ε : ℝ) : ℝ := gauss_product b n ε * (delta_ratio_pair_correlation_complexity b n ε / b) ^ b
def epsilon_factor (b n : ℕ) (ε : ℝ) : ℝ := max 3 (8 / (ε * (ε * delta_ratio_pair_correlation_complexity b n ε)))
def norm_bound_pair_correlation_complexity (b n : ℕ) (ε : ℝ) : ℝ := max 2 (|threshold_max_pair_correlation_complexity b n ε + ε * (ε / sigma_bound b n ε)| + 2)

def complexity_bound_pair_correlation_complexity (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100

def diagonal_complexity (k : ℕ) : ℕ := complexity_bound_pair_correlation_complexity (k ^ 2) k k

end bounded_height_framework_2.E.pair_correlation_complexity

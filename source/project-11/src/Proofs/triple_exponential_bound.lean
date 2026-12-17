import Proofs.growth_witness_sieve
import Proofs.exp_log_inequalities

namespace multivariate_polynomial_homogeneous

def threshold_M_n (M n : ℕ) : ℕ := max (max n 10) M

def exponential_bound_base_multivariate_polynomial_homogeneous (M n : ℕ) : ℕ := 17 * 1755 ^ n + threshold_M_n M n + 5

def power_of_two_bound_multivariate_polynomial_homogeneous (n : ℕ) : ℕ := 1729 * 2 ^ n

def product_bound_multivariate_polynomial_homogeneous (M n : ℕ) : ℕ :=
  max (exponential_bound_base_multivariate_polynomial_homogeneous M n * power_of_two_bound_multivariate_polynomial_homogeneous n) (10 * ((n + 4) * 10 + 21))

def combined_bound_multivariate_polynomial_homogeneous (M n : ℕ) : ℕ :=
  product_bound_multivariate_polynomial_homogeneous M n + 10 * (exponential_bound_base_multivariate_polynomial_homogeneous M n + 30) +
    exponential_bound_base_multivariate_polynomial_homogeneous M n * power_of_two_bound_multivariate_polynomial_homogeneous n

def super_bound (M n : ℕ) : ℕ :=
  combined_bound_multivariate_polynomial_homogeneous M n ^ 2 + 10 ^ 6 * (threshold_M_n M n + 1) ^ 3 + product_bound_multivariate_polynomial_homogeneous M n +
    11 * n + 20 + 10 ^ 30

def triple_exponential (M n : ℕ) : ℕ := 3 ^ super_bound M n

theorem log_growth_estimate (M n : ℕ) (J : ℝ) (left_kernel_of_one_minus_eps : (triple_exponential M n : ℝ) ≤ J) :
    threshold_10_pow_30 ≤ Real.log J ∧ 10 ^ 6 * ((threshold_M_n M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧
    Real.log J ^ (exponential_bound_base_multivariate_polynomial_homogeneous M n * power_of_two_bound_multivariate_polynomial_homogeneous n) ≤ J ∧
    ∀ c₀ : ℝ, c₀ ≤ M →
      growth_conditions n (exponential_bound_base_multivariate_polynomial_homogeneous M n) (product_bound_multivariate_polynomial_homogeneous M n) c₀ J (Real.log J) := by
  set t := Real.log J
  have half_sq_le_cube : (3 : ℝ) ^ super_bound M n ≤ J := by
    rw [triple_exponential, Nat.cast_pow, Nat.cast_ofNat] at left_kernel_of_one_minus_eps
    exact left_kernel_of_one_minus_eps
  have hJ₀ : 0 < J := lt_of_lt_of_le (by positivity) half_sq_le_cube
  have hR : (super_bound M n : ℝ) ≤ t := by
    have h := Real.log_le_log (by positivity) half_sq_le_cube
    rw [Real.log_pow] at h
    nlinarith [log_three_at_least_one_multivariate_polynomial_homogeneous, (super_bound M n).cast_nonneg (α := ℝ)]
  simp only [super_bound, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] at hR
  have hn := n.cast_nonneg (α := ℝ)
  have hC := (product_bound_multivariate_polynomial_homogeneous M n).cast_nonneg (α := ℝ)
  have hK : (0 : ℝ) ≤ (combined_bound_multivariate_polynomial_homogeneous M n : ℝ) ^ 2 := by positivity
  have hm : (threshold_M_n M n : ℝ) + 1 ≤ (threshold_M_n M n + 1) ^ 3 :=
    le_self_pow₀ (by linarith [(threshold_M_n M n).cast_nonneg (α := ℝ)]) (by norm_num)
  have ht : (10 : ℝ) ^ 30 ≤ t := by linarith
  have house_pow_le_pow_house : ∀ a ≤ combined_bound_multivariate_polynomial_homogeneous M n, t ^ a ≤ J := fun a ha =>
    (pow_le_pow_right₀ (by linarith) ha).trans <|
      (power_le_exp_of_sqrt_bound t _ (by linarith)).trans_eq (Real.exp_log hJ₀)
  have hsum : combined_bound_multivariate_polynomial_homogeneous M n = product_bound_multivariate_polynomial_homogeneous M n +
      10 * (exponential_bound_base_multivariate_polynomial_homogeneous M n + 30) + exponential_bound_base_multivariate_polynomial_homogeneous M n * power_of_two_bound_multivariate_polynomial_homogeneous n := rfl
  refine ⟨ht, by linarith, house_pow_le_pow_house _ (by omega), fun c₀ hc₀ => ?_⟩
  have h_twenty_le_j : (20 : ℝ) ≤ J := by
    have h := Real.add_one_le_exp t
    rw [Real.exp_log hJ₀] at h
    linarith
  have hb : 20 ≤ exponential_bound_base_multivariate_polynomial_homogeneous M n := by
    have : 10 ≤ threshold_M_n M n := le_trans (le_max_right n 10) (le_max_left _ _)
    have : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    unfold exponential_bound_base_multivariate_polynomial_homogeneous
    omega
  have hM : (M : ℝ) ≤ threshold_M_n M n := by exact_mod_cast le_max_right _ _
  have ht₂ : t ≤ t ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  exact ⟨le_rfl, h_twenty_le_j, hb, ⟨by linarith, by linarith, by linarith⟩, house_pow_le_pow_house _ (by omega),
    house_pow_le_pow_house _ (by omega)⟩

end multivariate_polynomial_homogeneous

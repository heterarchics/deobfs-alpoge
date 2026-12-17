import Proofs.growth_witness_sieve

namespace multivariate_polynomial_homogeneous

def approximation_monotone_in_exponent_multivariate_polynomial_homogeneous : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → bounded_by_power_multivariate_polynomial_homogeneous Q x w → w ≤ w' →
  bounded_by_power_multivariate_polynomial_homogeneous Q x w'

def approximation_mul_multivariate_polynomial_homogeneous : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [bounded_by_power_multivariate_polynomial_homogeneous Q x w]
  [bounded_by_power_multivariate_polynomial_homogeneous Q y w'], bounded_by_power_multivariate_polynomial_homogeneous Q (x * y) (w + w')

def approximation_add_multivariate_polynomial_homogeneous : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [bounded_by_power_multivariate_polynomial_homogeneous Q x w]
  [bounded_by_power_multivariate_polynomial_homogeneous Q y w'], bounded_by_power_multivariate_polynomial_homogeneous Q (x + y) (max w w' + 1)

def approximation_pow_multivariate_polynomial_homogeneous : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [bounded_by_power_multivariate_polynomial_homogeneous Q x w],
  bounded_by_power_multivariate_polynomial_homogeneous Q (x ^ k) (k * w)

def approximation_sqrt : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [bounded_by_power_multivariate_polynomial_homogeneous Q x w],
  bounded_by_power_multivariate_polynomial_homogeneous Q (√x) ((w + 1) / 2)

def approximation_integer : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], bounded_by_power_multivariate_polynomial_homogeneous Q (k : ℝ) k

def approximation_sum_multivariate_polynomial_homogeneous : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ),
  1 ≤ Q → (s.card : ℝ) ≤ Q ^ k → (∀ i ∈ s, bounded_by_power_multivariate_polynomial_homogeneous Q (f i) w) → bounded_by_power_multivariate_polynomial_homogeneous Q (∑ i ∈ s, f i) (k + w)

theorem approximation_monotone_proof : approximation_monotone_in_exponent_multivariate_polynomial_homogeneous := fun _ _ _ _ hQ hx hw =>
  ⟨hx.abs_le.trans (zpow_le_zpow_right₀ hQ hw)⟩

theorem approximation_mul_proof : approximation_mul_multivariate_polynomial_homogeneous := by
  intro Q x y w w' hQ hx hy
  have h_log_height_nonneg_2 : 0 < Q := zero_lt_one.trans_le hQ.out
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ h_log_height_nonneg_2.ne']
  exact mul_le_mul hx.abs_le hy.abs_le (abs_nonneg _) (zpow_nonneg h_log_height_nonneg_2.le _)

theorem approximation_add_proof : approximation_add_multivariate_polynomial_homogeneous := by
  intro Q x y w w' hQ hx hy
  have card_lower_bound_2 : (2 : ℝ) ≤ Q := hQ.out
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by linarith
  have h1 := hx.abs_le.trans (zpow_le_zpow_right₀ h_q_plus_one_bound (le_max_left w w'))
  have h2 := hy.abs_le.trans (zpow_le_zpow_right₀ h_q_plus_one_bound (le_max_right w w'))
  have h3 : 0 ≤ Q ^ max w w' := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  rw [zpow_add_one₀ (by linarith)]
  nlinarith [abs_add_le x y]

theorem approximation_pow_proof : approximation_pow_multivariate_polynomial_homogeneous := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.abs_le

theorem approximation_sqrt_proof : approximation_sqrt := by
  intro Q x w hQ hx
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := hQ.out
  have h_log_height_nonneg_2 : 0 < Q := zero_lt_one.trans_le h_q_plus_one_bound
  set m : ℤ := (w + 1) / 2
  have hx' : x ≤ Q ^ m * Q ^ m := by
    rw [← zpow_add₀ h_log_height_nonneg_2.ne']
    exact (le_abs_self x).trans (hx.abs_le.trans (zpow_le_zpow_right₀ h_q_plus_one_bound (by omega)))
  refine ⟨?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  exact (Real.sqrt_le_sqrt hx').trans_eq (Real.sqrt_mul_self (zpow_nonneg h_log_height_nonneg_2.le m))

theorem approximation_integer_proof : approximation_integer := by
  intro Q k hQ
  refine ⟨?_⟩
  rw [zpow_natCast, Nat.abs_cast]
  calc (k : ℝ) ≤ 2 ^ k := mod_cast Nat.lt_two_pow_self.le
    _ ≤ Q ^ k := by gcongr; exact hQ.out

theorem main_result_approximation_sum : approximation_sum_multivariate_polynomial_homogeneous := by
  intro ι Q s f w k hQ hcard hf
  have h_log_height_nonneg_2 : 0 < Q := zero_lt_one.trans_le hQ
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).abs_le
    _ = s.card * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := by gcongr
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ h_log_height_nonneg_2.ne', zpow_natCast]

end multivariate_polynomial_homogeneous

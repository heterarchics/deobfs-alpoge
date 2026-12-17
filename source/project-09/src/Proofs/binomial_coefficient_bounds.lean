import Proofs.nonarchimedean_coeff_bounds_2

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds

namespace binomial_coefficient_bounds_2

theorem plus_one_upper_bound (r n : ℕ) (hn : 1 ≤ n) :
    scaled_power_r_n r n + 1 ≤ (r + 1) * n * (power_r_n r n + 1) := by
  have hk : 1 ≤ (r + 1) * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
  unfold scaled_power_r_n
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem binomial_power_bound_binomial_coefficient_bounds_2 (r n : ℕ) (hn : 1 ≤ n) :
    (scaled_power_r_n r n + 1) ^ r ≤ power_r_n r n * (power_r_n r n + 1) ^ r := by
  calc (scaled_power_r_n r n + 1) ^ r ≤ ((r + 1) * n * (power_r_n r n + 1)) ^ r :=
        Nat.pow_le_pow_left (plus_one_upper_bound r n hn) r
    _ = power_r_n r n * (power_r_n r n + 1) ^ r := by rw [mul_pow]; rfl

end binomial_coefficient_bounds_2

theorem binomial_bounds_conjunction : binomial_coefficient_bounds_2 := by
  intro r n hn
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc (scaled_power_r_n r n + 1) ^ r ≤ power_r_n r n * (power_r_n r n + 1) ^ r :=
        binomial_coefficient_bounds_2.binomial_power_bound_binomial_coefficient_bounds_2 r n hn
    _ < (power_r_n r n + 1) * (power_r_n r n + 1) ^ r :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (Nat.succ_pos _) r)
    _ = (power_r_n r n + 1) ^ r * (power_r_n r n + 1) := Nat.mul_comm _ _

end bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds

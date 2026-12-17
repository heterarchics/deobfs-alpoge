module
public import Proofs.fermat_power_sum_uniqueness

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

private theorem divisor_of_g_is_one {d g : ℕ} (hg : 0 < g) (h : d * g ∣ g) : d = 1 := by
  have h1 : d * g ∣ 1 * g := by rwa [one_mul]
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hg h1)

private theorem mul_dvd_of_dvd_mul {a g A d : ℕ} (ha : a = g * A) (hd : d ∣ A) : d * g ∣ a := by
  rw [ha, mul_comm g A]
  exact Nat.mul_dvd_mul_right hd g

theorem main_common_factor_decomposition_result : common_factor_decomposition := by
  intro N a b a' b' _ ha _ _ _ h
  set g := Nat.gcd (Nat.gcd a b) (Nat.gcd a' b') with g_def_2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have hga : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have h_bound_in_sphere : g ∣ a' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have h_gb_prop : g ∣ b' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have idempotent_commutes_with_a : a = g * (a / g) := (Nat.mul_div_cancel' hga).symm
  have matrix_dim : b = g * (b / g) := (Nat.mul_div_cancel' hgb).symm
  have ea' : a' = g * (a' / g) := (Nat.mul_div_cancel' h_bound_in_sphere).symm
  have eb' : b' = g * (b' / g) := (Nat.mul_div_cancel' h_gb_prop).symm
  refine ⟨g, a / g, b / g, a' / g, b' / g, hg, idempotent_commutes_with_a, matrix_dim, ea', eb', ?_, ?_⟩
  · intro d h_val_nonneg d_le_b h_lift_kahler_eq h_dim
    apply divisor_of_g_is_one hg
    rw [g_def_2]
    exact Nat.dvd_gcd (Nat.dvd_gcd (mul_dvd_of_dvd_mul idempotent_commutes_with_a h_val_nonneg) (mul_dvd_of_dvd_mul matrix_dim d_le_b))
      (Nat.dvd_gcd (mul_dvd_of_dvd_mul ea' h_lift_kahler_eq) (mul_dvd_of_dvd_mul eb' h_dim))
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hg N)
    rw [mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← idempotent_commutes_with_a, ← matrix_dim, ← ea', ← eb']
    exact h

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

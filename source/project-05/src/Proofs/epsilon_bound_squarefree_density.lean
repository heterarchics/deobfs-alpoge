module
public import Proofs.computable_height_bound_params

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

open Polynomial bounded_height_framework.squarefree_value_density_3

namespace main_conjunction

theorem epsilon_formula (r A : ℕ) : epsilon_bound_squarefree_value_density_3 r (A : ℝ) = 1 / ((8 * r * (A + 1) : ℕ) : ℝ) := by
  unfold epsilon_bound_squarefree_value_density_3
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  ring

theorem epsilon_pos_epsilon_bound_properties {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : 0 < epsilon_bound_squarefree_value_density_3 r (A : ℝ) := by
  rw [epsilon_formula]
  have : 0 < 8 * r * (A + 1) := Nat.mul_pos (Nat.mul_pos (by norm_num) hr) (Nat.succ_pos A)
  positivity

theorem epsilon_le_half {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : epsilon_bound_squarefree_value_density_3 r (A : ℝ) ≤ 1 / 2 := by
  rw [epsilon_formula]
  have z_sub_x_ne_zero : 2 ≤ 8 * r * (A + 1) := by nlinarith
  have h_m_bound_2 : (2 : ℝ) ≤ ((8 * r * (A + 1) : ℕ) : ℝ) := by exact_mod_cast z_sub_x_ne_zero
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end main_conjunction

open main_conjunction in
theorem main_result_86 (hS : separable_discriminant_shift) (h3 : evaluation_logarithmic_bounds) (hW : cardinality_bound_from_gap_condition_computable_height_bound_parameters_3) : main_conjunction := by
  intro f H A hsep hr hH hL X
  have hC := hW (small_prime_square_divisor f) (epsilon_bound_squarefree_value_density_3 f.natDegree (A : ℝ)) (2 * H + 2) (exponential_bound_param f.natDegree H A)
    (epsilon_pos_epsilon_bound_properties hr A) (epsilon_le_half hr A)
    (fun m s t hm hs hst ht => h3 f H A (2 * H + 2) hsep hr hH hL (hS f H hsep hH) m s t hm hs hst ht) X
  rw [epsilon_formula] at hC
  exact hC

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

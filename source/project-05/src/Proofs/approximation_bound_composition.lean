module
public import Proofs.separable_poly_approximation
public import Proofs.squarefree_value_density_4

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

namespace epsilon_bound_algebraic_identity

theorem arithmetic_identity (r A : ℕ) :
    (1 : ℝ) - 1 / ((2 * (8 * r * (A + 1)) : ℕ) : ℝ) = 1 - epsilon_bound_squarefree_value_density_3 r A / 2 := by
  unfold epsilon_bound_squarefree_value_density_3
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  rw [div_div, mul_comm (2 : ℝ)]

end epsilon_bound_algebraic_identity

open epsilon_bound_algebraic_identity in
theorem approximation_property_with_composed_bounds_proof : epsilon_bound_algebraic_identity := by
  intro Cb S hB hS f H k A hsep hr hH hk hF X
  have hL : separable_poly_log_height_bound (3 * f.natDegree) (1 / 4) A := bounded_height_framework.squarefree_value_density_3.diophantine_approximation_from_f_condition (by omega) hF
  have z_sub_x_ne_zero : 8 ≤ 8 * f.natDegree * (A + 1) := by
    have := Nat.mul_le_mul hr (Nat.succ_le_succ (Nat.zero_le A))
    nlinarith
  have log_bound_2 := hS f H k (8 * f.natDegree * (A + 1)) (Cb f.natDegree H A) hsep hr hH hk z_sub_x_ne_zero
    (hB f H A hsep hr hH hL) X
  rw [arithmetic_identity] at log_bound_2
  exact log_bound_2

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

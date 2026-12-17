import Proofs.flat_complexity_tower_bound
import Proofs.prime_computation_bounds
import Proofs.flat_structure_bounds

namespace bounded_height_framework.Flat.paired_orthogonality
open E.hydra_growth_complexity_bounds bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open eventually_rat_approximation_pow4 (monotone_in_y_growth_bounds_diophantine)

def flat_growth_function : ℕ → ℕ := flat_iteration_degree_bound fun a => bound_B_flatness_system_polynomials_and_solution_existence (flat_bound_function 2 (5 * a ^ 2))

theorem flat_growth_bound (t : ℕ) : flat_growth_function t ≤ 2 ^ (4096 * (t + 1)) ^ 864 := by
  obtain ⟨y, hy⟩ : ∃ y, y = Nat.log 2 (t + 1) := ⟨_, rfl⟩
  have t₁ : t + 1 ≤ 2 ^ (y + 1) := hy ▸ (Nat.lt_pow_succ_log_self one_lt_two _).le
  have t₂ : 2 ^ y ≤ t + 1 := hy ▸ Nat.pow_log_le_self 2 t.succ_ne_zero
  have hr : digit_weight t + 1 ≤ 2 ^ (y + 6) := by
    rw [digit_weight, pow_add] at *
    omega
  have ha : flat_polynomial_degree (digit_weight t) ≤ 2 ^ (24 * y + 264) :=
    calc _ ≤ (2 ^ 20 * (digit_weight t + 1) ^ 4) ^ 6 := Nat.pow_le_pow_left (by
            have : 0 < (digit_weight t + 1) ^ 3 := by positivity
            rw [omega_tprod, flat_degree_bound, pow_succ _ 3]
            nlinarith [Nat.zero_le (digit_weight t * (digit_weight t + 1) ^ 3)]) 6
      _ ≤ (2 ^ 20 * (2 ^ (y + 6)) ^ 4) ^ 6 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, show (20 + (y + 6) * 4) * 6 = 24 * y + 264 by ring]
  unfold flat_growth_function flat_iteration_degree_bound bound_B_flatness_system_polynomials_and_solution_existence
  generalize flat_polynomial_degree (digit_weight t) = a at ha
  generalize hx : 24 * y + 264 = x at ha
  have c := @tower_bound_large_y 0 (2 * x + 100) (by omega)
  have up : ∀ {v i : ℕ}, v ≤ 2 ^ i → i ≤ 2 * x + 100 → equiv_structure 0 (2 * x + 100) 0 v := fun h hi =>
    tower_bound_of_single_exp (h.trans (Nat.pow_le_pow_right two_pos hi))
  have hk : equiv_structure 0 (2 * x + 100) 16 (bound_k a) := ((c 1000).mul ((up ha (by omega)).pow 4)).mono (by decide)
  have hb : 5 * a ^ 2 ≤ 2 ^ (2 * x + 6) := by
    rw [pow_add, mul_comm, mul_comm 2 x, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) (by norm_num)
  have F := flat_bound_on_computation (by omega) two_pos (Nat.le_self_pow (by omega) 2) hb hk
  have c' := @tower_bound_large_y 0 (36 * x + 430) (by omega)
  have m := monotone_in_y_growth_bounds_diophantine (up ((Nat.le_succ _).trans hr) (by omega)) (show _ ≤ 36 * x + 430 by omega)
  refine le_trans (equiv_structure.mono (c' := 20) ((((((c' 100).mul (monotone_in_y_growth_bounds_diophantine hk (by omega))).mul (F.add (c' 1))).pow 2).add
    ((c' 40).mul (m.pow 2)))) (by decide)) (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (36 * x + 430 + 20) ≤ 2 ^ ((12 + y) * 864) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ _ := by
      rw [pow_mul, pow_add]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ t₂) _

theorem flat_implies_main (h : flat_symmetric_bound flat_growth_function (tower_exponent_bound_main_estimates_and_descent 2)) : flat_complexity_bound := fun t F _ _ x h₀ h₁ =>
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  (h t F x h₀ h₁).trans (add_le_add le_rfl (mul_le_mul (Nat.cast_le.2 (flat_growth_bound t))
    (pow_le_pow_right₀ one (by decide)) (by positivity) (Nat.cast_nonneg _)))

end bounded_height_framework.Flat.paired_orthogonality

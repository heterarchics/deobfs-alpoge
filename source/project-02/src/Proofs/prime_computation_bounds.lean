import Proofs.flatness_condition
import Proofs.iterated_quadratic_form_bounds
import Proofs.power_bound_threshold_existence

namespace bounded_height_framework.Flat
open E E.hydra_growth_complexity_bounds bounded_height_framework.algebraic_number_theory_minkowski.paired_orthogonality
open eventually_rat_approximation_pow4 (monotone_in_y_growth_bounds_diophantine)
open dynamical_system_data (power_closure)

theorem bound_on_prime_function {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : tower_exponent_bound_main_estimates_and_descent n ≤ 2 ^ (3 * x + 56) :=
  calc tower_exponent_bound_main_estimates_and_descent n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((power_of_two_bounds_2.power_bound_inequality_natural h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem flat_bound_on_computation {x n b k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (a₁ : b ≤ 2 ^ (2 * x + 6))
    (hk : equiv_structure 0 (2 * x + 100) 16 k) : equiv_structure 0 (36 * x + 430) 0 (flat_bound_function n b k) := by
  have c := @tower_bound_large_y 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  unfold flat_bound_function aux_bound_F auxiliary_bound_n_a_k tower_height_bound_main_estimates_and_descent
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have T : equiv_structure 0 (9 * x + 145) 0 (adelic_transcendence_setup.tower_exponent_fn b b n k) :=
    monotone_in_y_growth_bounds_diophantine (power_closure ((((c 2).mul hk).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize adelic_transcendence_setup.tower_exponent_fn b b n k = R at T
  have c₁ := @tower_bound_large_y 0 (9 * x + 145) (by omega)
  have h2 : equiv_structure 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := eventually_rat_approximation_pow4.composite_step (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (monotone_in_y_growth_bounds_diophantine (power_closure h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).shift_y
  have m := ((monotone_in_y_growth_bounds_diophantine (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((monotone_in_y_growth_bounds_diophantine (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := monotone_in_y_growth_bounds_diophantine (power_closure Q (bound_on_prime_function h₀ hn)) (show _ ≤ 36 * x + 420 by omega)
  have u := @tower_bound_large_y 0 (36 * x + 420) (by omega) 1
  exact monotone_in_y_growth_bounds_diophantine (((M.add u).mul (monotone_in_y_growth_bounds_diophantine T (by omega))).mono (c' := 10) (by decide)) (by omega)

end bounded_height_framework.Flat

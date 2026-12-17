import Proofs.ramsey_complexity_bounds
import Proofs.tower_function_bounds

namespace bounded_height_framework.tower_data_probabilistic_independence_bounds
open E height_bound_monomial_system E.hydra_growth_complexity_bounds

def size_and_degree_bounds : Prop := ∀ d t : ℕ, 1 ≤ degree_threshold_bound d t ∧ degree_threshold_bound d t ≤ 2 ^ (height_bound_monomial_system.s_eq_lam E.witt_approximation_core.Q_times_opaque_zero_le_J d t + 8) ∧ 1 ≤ size d t ∧ size d t ≤ 2 ^ 2 ^ (8 * degree_threshold_bound d t)

theorem power_closure {y c a b j : ℕ} (ha : equiv_structure 0 y c a) (hb : b ≤ 2 ^ j) : equiv_structure 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

theorem log_bound_double_inequality (l : ℕ) : l ≤ witt_approximation_core.specialized_power_bound l + 1 ∧ witt_approximation_core.specialized_power_bound l + 1 ≤ 2 ^ (l + 7) := by
  have e : witt_approximation_core.specialized_power_bound l + 1 = 2 ^ (2 * ((l + 6 + 1) / 2)) := by
    rw [witt_approximation_core.specialized_power_bound, witt_approximation_core.power_bound_formula, witt_approximation_core.base_parameter_b, pow_mul, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)),
      show 4 = 2 ^ 2 from rfl]
  rw [e]
  exact ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)), Nat.pow_le_pow_right two_pos (by omega)⟩

theorem polynomial_exponential_bound_ramsey_complexity_bounds {d r : ℕ} (hr : 1 ≤ r) (hd : d ≤ r) : (17 + 3 * r ^ 2) * d ≤ 2 ^ (100 * r + 8) := by
  have h₁ : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  calc (17 + 3 * r ^ 2) * d ≤ 2 ^ 5 * r ^ 2 * r := Nat.mul_le_mul (by omega) hd
    _ = 2 ^ 5 * r ^ 3 := by ring
    _ ≤ 2 ^ 5 * (2 ^ r) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
    _ = 2 ^ (5 + r * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (100 * r + 8) := Nat.pow_le_pow_right two_pos (by omega)

theorem quadratic_form_bound_under_size_constraints {d r l S : ℕ} (hl : 20 ≤ l) (hr : r ≤ l) (hd : d ≤ l) (hS : witt_approximation_core.specialized_power_bound l + 1 = S) :
    equiv_structure 0 (S + 2 * S) 40 (threshold_k d r witt_approximation_core.Q_times_opaque_zero_le_J l (witt_approximation_core.specialized_power_bound l) (witt_approximation_core.main_bound_power_sum_bounds l)) := by
  have h_large_prime : l ≤ S := hS ▸ (log_bound_double_inequality l).1
  have small : ∀ {y a : ℕ}, a ≤ y → equiv_structure 0 y 0 a := fun h => tower_bound_of_single_exp (h.trans Nat.lt_two_pow_self.le)
  have n₀ := @tower_bound_large_y 0 S (by omega)
  have n := @tower_bound_large_y 0 (S + 2 * S) (by omega)
  have N := ((n₀ 2).mul (((n₀ 8).mul ((small hS.le).pow 2)).mul
    ((small h_large_prime).add (n₀ (witt_approximation_core.combined_param + 2) (by decide))))).add (n₀ 1)
  have κ : equiv_structure 0 (S + 2 * S) 20 (witt_approximation_core.main_bound_power_sum_bounds l + 1) :=
    ((power_closure N (Nat.pow_le_pow_right two_pos (show 2 * witt_approximation_core.specialized_power_bound l ≤ 2 * S by omega))).weight_dominate
      (succ_le_tower_bound _ _)).mono (by decide)
  have P : equiv_structure 0 (S + 2 * S) 2 ((8 * d) ^ (d + 1)) :=
    power_closure ((n₀ 8).mul (small (hd.trans h_large_prime)))
      ((show d + 1 ≤ 2 * S by omega).trans Nat.lt_two_pow_self.le)
  have D : equiv_structure 0 (S + 2 * S) 0 d := small (by omega)
  have R : equiv_structure 0 (S + 2 * S) 0 r := small (by omega)
  have L : equiv_structure 0 (S + 2 * S) 0 l := small (by omega)
  have M : equiv_structure 0 (S + 2 * S) 0 (witt_approximation_core.specialized_power_bound l + 1) := small (by omega)
  exact ((((n 100).mul D).mul (R.pow 4)).mul ((((n 8).mul (M.pow 2)).mul ((L.add (n witt_approximation_core.Q_times_opaque_zero_le_J (by decide))).add (n 1))).add
    (P.mul κ))).mono (by decide)

theorem combined_degree_bound_positivity (k : ℕ) : 0 < combined_degree_bound_bounded_height_framework k :=
  Nat.mul_pos (by positivity) (Nat.add_pos_right _ (Nat.mul_pos (by norm_num) (Nat.pow_pos k.succ_pos)))

theorem size_degree_bounds_holds : size_and_degree_bounds := by
  intro d t
  have e : s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t = 100 * rank_bound_height_bound_monomial_system d t := by rw [s_eq_lam, rank_bound_height_bound_monomial_system, witt_approximation_core.final_param_eq_54]; ring
  have h1 := at_least_two_bounded_height_framework d t
  have h2 := opaque_function_lower_bound_8d d t
  rw [degree_threshold_bound, size, auxiliary_bound_computation]
  generalize s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t = l at e ⊢
  generalize rank_bound_height_bound_monomial_system d t = r at e h1 h2 ⊢
  obtain ⟨m₁, m₂⟩ := log_bound_double_inequality l
  have K := quadratic_form_bound_under_size_constraints (d := d) (r := r) (l := l) (by omega) (by omega) (by omega) rfl
  have O : _ ≤ 2 ^ 2 ^ (_ + _) := (base_bound (by omega) K.shift_y).mono (c' := 100) (by decide)
  exact ⟨le_max_of_le_right (by omega), max_le (e ▸ polynomial_exponential_bound_ramsey_complexity_bounds (by omega) (by omega))
    (m₂.trans (Nat.pow_le_pow_right two_pos (by omega))), combined_degree_bound_positivity _,
    O.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))⟩

end bounded_height_framework.tower_data_probabilistic_independence_bounds

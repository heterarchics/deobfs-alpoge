import Proofs.size_tower_growth_bounds
import Proofs.roth_height_bound_3

namespace bounded_height_framework.V.height_bound_roth_theorem.implication_to_frame_existence
open diophantine_approximation_height_bounds (sub_fin_succ)

theorem sum_le_tower_two_succ (h k x : ℕ) : sub_fin_succ (h + k) x = sub_fin_succ h (sub_fin_succ k x) := by
  induction h with
  | zero => simp [diophantine_approximation_height_bounds.sub_fin_succ]
  | succ h ih => rw [Nat.add_right_comm, diophantine_approximation_height_bounds.sub_fin_succ, ih, diophantine_approximation_height_bounds.sub_fin_succ]

theorem f_h_monotone (h : ℕ) : Monotone (sub_fin_succ h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

theorem n_le_opaque_fn (h x : ℕ) : x ≤ sub_fin_succ h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

def auxiliary_growth_function_implicit_function_and_derivation_system (g : ℕ) : ℕ := g + 1 + threshold_power (g + 1) 1 + threshold_power (g + 1) 2

theorem lift_linear_bound {g d : ℕ} (hd : d ≤ g) :
    10 ^ 4 * (g + d + 1) ^ 3 + 4 * (auxiliary_growth_function_implicit_function_and_derivation_system g + 1) ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (g + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (g + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h2 : 1 ≤ g + 1 := by omega
  have reduction_coordinate_height_dichotomy : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right h2 (by norm_num)
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 2) ^ 2 ≤ 4 * (g + 1) ^ 3 := by nlinarith
  have h4 : g + 2 ≤ 2 * (g + 1) ^ 3 := by linarith
  have h5 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ h2
  simp only [auxiliary_growth_function_implicit_function_and_derivation_system, threshold_power, pow_one]
  nlinarith

theorem exponential_bound_on_error_schedule {g d : ℕ} (hd : d ≤ g) : error_schedule_ab (g + d) (2 ^ auxiliary_growth_function_implicit_function_and_derivation_system g) ≤ error_schedule_g g := by
  have he := lift_linear_bound hd
  unfold error_schedule_ab error_schedule_g
  rw [show (5 : ℕ) = 4 + 1 from rfl, sum_le_tower_two_succ]
  refine f_h_monotone 4 ?_
  have hb : (2 ^ auxiliary_growth_function_implicit_function_and_derivation_system g + 1) ^ 4 ≤ 2 ^ (4 * (auxiliary_growth_function_implicit_function_and_derivation_system g + 1)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := auxiliary_growth_function_implicit_function_and_derivation_system g); omega) 4
  calc 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * (2 ^ auxiliary_growth_function_implicit_function_and_derivation_system g + 1)
      ≤ 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * 2 ^ (4 * (auxiliary_growth_function_implicit_function_and_derivation_system g + 1)) :=
        Nat.mul_le_mul_left _ ((Nat.le_self_pow (by norm_num) _).trans hb)
    _ = 2 ^ (10 ^ 4 * (g + d + 1) ^ 3 + 4 * (auxiliary_growth_function_implicit_function_and_derivation_system g + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (10 ^ 8 * (g + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) he
    _ = sub_fin_succ 1 (10 ^ 8 * (g + 1) ^ 3) := rfl

theorem size_bound_of_auxiliary_growth_function (g : ℕ) : size (auxiliary_growth_function_implicit_function_and_derivation_system g) ≤ error_schedule_g g := by
  have he := lift_linear_bound (le_refl g)
  unfold error_schedule_g
  rw [show (5 : ℕ) = 2 + 3 from rfl, sum_le_tower_two_succ]
  refine f_h_monotone 2 ?_
  exact (show auxiliary_growth_function_implicit_function_and_derivation_system g ≤ 10 ^ 8 * (g + 1) ^ 3 by omega).trans (n_le_opaque_fn 3 _)

theorem size_gt_identity (g : ℕ) : g < size (auxiliary_growth_function_implicit_function_and_derivation_system g) :=
  (show g < auxiliary_growth_function_implicit_function_and_derivation_system g by unfold auxiliary_growth_function_implicit_function_and_derivation_system; omega).trans_le (L_le_size_L _)

end bounded_height_framework.V.height_bound_roth_theorem.implication_to_frame_existence

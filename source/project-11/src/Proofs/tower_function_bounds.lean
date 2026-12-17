import Proofs.iterated_power_growth_bound
import Proofs.admissible_prime_approximation
import Proofs.nat_param_bounds

namespace bounded_height_framework.E
open height_bound_monomial_system diophantine_approximation_height_bounds

namespace hydra_growth_complexity_bounds

theorem tower_add_subadditive (h y c : ℕ) : sub_fin_succ h y + c ≤ sub_fin_succ h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ sub_fin_succ h y := Nat.two_pow_pos _
    rw [sub_fin_succ, pow_add]
    nlinarith

theorem tower_function_monotone_in_second_arg (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : sub_fin_succ h y ≤ sub_fin_succ h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (tower_add_subadditive h y c)

theorem tower_lower_bound_tower_factorial_exp_bounds (h y : ℕ) : y ≤ sub_fin_succ h y := by
  simpa using (Nat.le_add_left y _).trans (tower_add_subadditive h 0 y)

def equiv_structure (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ sub_fin_succ h (y + c)

variable {h y c c' a b : ℕ}

theorem equiv_structure.mono (ha : equiv_structure h y c a) (hc : c ≤ c') : equiv_structure h y c' a :=
  ha.trans (tower_function_monotone_in_second_arg (h + 2) (Nat.add_le_add_left hc y))
theorem equiv_structure.weight_dominate (ha : equiv_structure h y c a) (hb : b ≤ a) : equiv_structure h y c b := hb.trans ha
theorem tower_bound_of_single_exp (ha : a ≤ 2 ^ (y + c)) : equiv_structure h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (tower_lower_bound_tower_factorial_exp_bounds (h + 1) _))
theorem tower_bound_large_y (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : equiv_structure h y 0 a :=
  tower_bound_of_single_exp (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem equiv_structure.pow (ha : equiv_structure h y c a) (e : ℕ) : equiv_structure h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (tower_add_subadditive h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem equiv_structure.mul (ha : equiv_structure h y c a) (hb : equiv_structure h y c' b) : equiv_structure h y (max c c' + 2) (a * b) :=
  (equiv_structure.pow (a := 2 ^ 2 ^ sub_fin_succ h (y + max c c')) le_rfl 2).weight_dominate
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem equiv_structure.add (ha : equiv_structure h y c a) (hb : equiv_structure h y c' b) : equiv_structure h y (max c c' + 2) (a + b) := by
  refine (equiv_structure.pow (a := 2 ^ 2 ^ sub_fin_succ h (y + max c c')) le_rfl 2).weight_dominate
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem equiv_structure.exp (ha : equiv_structure h y c a) : equiv_structure (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem equiv_structure.up (ha : equiv_structure h y c a) : equiv_structure (h + 1) y c a := ha.exp.weight_dominate Nat.lt_two_pow_self.le
theorem equiv_structure.pow_step (ha : equiv_structure (h + 1) y c a) (hb : equiv_structure h y c' b) : equiv_structure (h + 1) y (max c c' + 2) (a ^ b) :=
  (equiv_structure.mul (a := 2 ^ 2 ^ sub_fin_succ h (y + c)) le_rfl hb).exp.weight_dominate
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem equiv_structure.shift_y (ha : equiv_structure h y c a) : equiv_structure h (y + c) 0 a := ha
theorem equiv_structure.shift_y_back (ha : equiv_structure h (y + c) c' a) : equiv_structure h y (c + c') a := by
  rwa [equiv_structure, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : equiv_structure h y 0 k)
include hy hk

omit hy hk

theorem succ_le_tower_bound (S N : ℕ) : witt_approximation_core.iterate_triangular_product S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [witt_approximation_core.iterate_triangular_product]
  | succ S ih =>
    rw [witt_approximation_core.iterate_triangular_product, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [witt_approximation_core.triangular_number_times_two, witt_approximation_core.iterate_triangular_product]
    nlinarith

end hydra_growth_complexity_bounds
open hydra_growth_complexity_bounds

end bounded_height_framework.E

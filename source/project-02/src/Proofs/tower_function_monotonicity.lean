module
public import Proofs.iterated_power_growth_bound

public section

namespace bounded_height_framework.transcendence_degree_height_bounds.tower_function_monotonicity
open diophantine_approximation_height_bounds

theorem tower_le_two_pow : ∀ (h y : ℕ), y ≤ sub_fin_succ h y
  | 0, _ => le_rfl
  | h + 1, y => (tower_le_two_pow h y).trans Nat.lt_two_pow_self.le

theorem tower_monotone_right : ∀ (h : ℕ) {y z : ℕ}, y ≤ z → sub_fin_succ h y ≤ sub_fin_succ h z
  | 0, _, _, hyz => hyz
  | h + 1, _, _, hyz => Nat.pow_le_pow_right (by norm_num) (tower_monotone_right h hyz)

theorem tower_strict_mono_right : ∀ (h y : ℕ), sub_fin_succ h y < sub_fin_succ h (y + 1)
  | 0, y => Nat.lt_succ_self y
  | h + 1, y => Nat.pow_lt_pow_right (by norm_num) (tower_strict_mono_right h y)

theorem tower_composition_tower_function_monotonicity (k y : ℕ) : ∀ h, sub_fin_succ h (sub_fin_succ k y) = sub_fin_succ (h + k) y
  | 0 => by rw [Nat.zero_add]; rfl
  | h + 1 => by
    rw [Nat.add_right_comm h 1 k]
    exact congrArg (2 ^ ·) (tower_composition_tower_function_monotonicity k y h)

theorem tower_succ_succ_doubling (h y : ℕ) : 2 * sub_fin_succ (h + 1) y ≤ sub_fin_succ (h + 1) (y + 1) := by
  change 2 * 2 ^ sub_fin_succ h y ≤ 2 ^ sub_fin_succ h (y + 1)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (tower_strict_mono_right h y)

theorem tower_succ2_succ_multiplicative (h y : ℕ) : sub_fin_succ (h + 2) y * sub_fin_succ (h + 2) y ≤ sub_fin_succ (h + 2) (y + 1) := by
  change 2 ^ sub_fin_succ (h + 1) y * 2 ^ sub_fin_succ (h + 1) y ≤ 2 ^ sub_fin_succ (h + 1) (y + 1)
  rw [← pow_add, ← two_mul]
  exact Nat.pow_le_pow_right (by norm_num) (tower_succ_succ_doubling h y)

variable {h h' y y' z a b n : ℕ}

theorem tower_le_implies_le_of_le (hn : n ≤ y) : n ≤ sub_fin_succ h y := hn.trans (tower_le_two_pow h y)

theorem tower_monotone_both_args_tower_function_monotonicity (ha : a ≤ sub_fin_succ h y) (hh : h ≤ h') (hyz : y ≤ z) : a ≤ sub_fin_succ h' z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  refine (ha.trans (tower_monotone_right h hyz)).trans ?_
  rw [Nat.add_comm, ← tower_composition_tower_function_monotonicity]
  exact tower_le_two_pow k _

theorem tower_succ_bound_add (ha : a ≤ sub_fin_succ h y) (hyz : y + 1 ≤ z) : a + 1 ≤ sub_fin_succ h z :=
  (Nat.succ_le_of_lt (lt_of_le_of_lt ha (tower_strict_mono_right h y))).trans (tower_monotone_right h hyz)

theorem tower_succ_bound_sum (ha : a ≤ sub_fin_succ (h + 1) y) (hb : b ≤ sub_fin_succ (h + 1) y') (hyz : y + 1 ≤ z)
    (h_mul_cancel : y' + 1 ≤ z) : a + b ≤ sub_fin_succ (h + 1) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  have ha' := ha.trans (tower_monotone_right (h + 1) (show y ≤ w by omega))
  have hb' := hb.trans (tower_monotone_right (h + 1) (show y' ≤ w by omega))
  have := tower_succ_succ_doubling h w
  omega

theorem tower_succ2_bound_product (ha : a ≤ sub_fin_succ (h + 2) y) (hb : b ≤ sub_fin_succ (h + 2) y') (hyz : y + 1 ≤ z)
    (h_mul_cancel : y' + 1 ≤ z) : a * b ≤ sub_fin_succ (h + 2) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  exact (Nat.mul_le_mul (ha.trans (tower_monotone_right (h + 2) (show y ≤ w by omega)))
    (hb.trans (tower_monotone_right (h + 2) (show y' ≤ w by omega)))).trans (tower_succ2_succ_multiplicative h w)

theorem two_pow_a_le_bound (ha : a ≤ sub_fin_succ h y) : 2 ^ a ≤ sub_fin_succ (h + 1) y :=
  Nat.pow_le_pow_right (by norm_num) ha

end bounded_height_framework.transcendence_degree_height_bounds.tower_function_monotonicity

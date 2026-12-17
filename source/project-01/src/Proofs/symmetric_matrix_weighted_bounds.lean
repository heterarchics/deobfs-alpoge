import Proofs.growth_bound_algebra

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym main_result_3_2 transcendence_flatness_framework)
variable {g M : ℕ} {w w' : upper_triangle_function g → ℝ} {f f' : upper_triangle_function g → ℂ} {n n' a b c : ℤ} {F F' : upper_triangle_function g → valuation_ring_structure g} {v : upper_triangle_function g}

namespace grid_pair

theorem lower_bound_linear_plus_sixteen (g : ℕ) : 2 * g + 16 ≤ not_of_pred g := le_trans (by nlinarith) Nat.lt_two_pow_self.le

theorem o_real_lower_bounds (g : ℕ) : (2 : ℝ) * g ≤ not_of_pred g ∧ (16 : ℝ) ≤ not_of_pred g := by
  have := lower_bound_linear_plus_sixteen g
  exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩

theorem pair_of_fin2 (h : delta_integrality_condition g M) : iterated_power_tower_bounded_height_finiteness 2 (g + 8) ≤ M / 2 ∧ not_of_pred g ^ 16 ≤ M / 2 := by
  have a : iterated_power_tower_bounded_height_finiteness 2 (g + 8) ≤ M / 2 := (Nat.le_div_iff_mul_le two_pos).2 (le_trans
    (show 2 ^ (iterated_power_tower_bounded_height_finiteness 1 (g + 8) + 1) ≤ _ from Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self) h.1)
  refine ⟨a, le_trans ?_ a⟩
  rw [not_of_pred, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (g + 4 + 4) from (Nat.mul_le_mul_right 16 ?_).trans_eq
    (pow_add 2 _ 4).symm)
  clear a h
  induction g with
  | zero => norm_num
  | succ g ih => rw [add_right_comm, pow_succ 2]; exact le_trans (by ring_nf; omega) (Nat.mul_le_mul_right 2 ih)

theorem sym_transpose_eq_self (v : upper_triangle_function g) (i j : Fin g) : sym v j i = sym v i j := by
  rcases lt_trichotomy i j with h | rfl | h
  exacts [by simp [sym, h.le, h.not_ge], rfl, by simp [sym, h.le, h.not_ge]]

def antisym_to_sym_linear : upper_triangle_function g →ₗ[ℂ] valuation_ring_structure g where
  toFun := sym
  map_add' x y := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' z x := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl

theorem diagonal_entry_positive_lower_bound (ratio_le_sum_cross : v ∈ reduction_structure_residue_map_module_structure g) (i : Fin g) : 0 < tail_2 v i i ∧ 1 ≤ (not_of_pred g : ℝ) ^ (2 : ℤ) * tail_2 v i i ^ 2 := by
  have h := ratio_le_sum_cross.1 i
  refine ⟨(mul_pos_iff_of_pos_left (by linarith [(o_real_lower_bounds g).2])).1 (zero_lt_one.trans h), ?_⟩
  rw [zpow_ofNat, ← mul_pow]
  exact one_le_pow₀ h.le

end grid_pair
end approximation_growth_bounds.P

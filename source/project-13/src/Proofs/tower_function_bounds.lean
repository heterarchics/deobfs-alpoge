import Proofs.iterated_power_growth_bound
import Proofs.admissible_approximation_framework
import Proofs.scaled_monomial_transform
import Proofs.algebraic_height_properties
import Proofs.power_bound_geometric_decay

namespace bounded_height_framework.E
open height_bound_monomial_system diophantine_approximation_height_bounds

namespace hydra_growth_complexity_bounds

theorem tower_function_add_monotonicity (h y c : ℕ) : dense_subring_structure_construction h y + c ≤ dense_subring_structure_construction h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ dense_subring_structure_construction h y := Nat.two_pow_pos _
    rw [dense_subring_structure_construction, pow_add]
    nlinarith

theorem tower_two_monotone (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : dense_subring_structure_construction h y ≤ dense_subring_structure_construction h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (tower_function_add_monotonicity h y c)

theorem nat_le_tower_two (h y : ℕ) : y ≤ dense_subring_structure_construction h y := by
  simpa using (Nat.le_add_left y _).trans (tower_function_add_monotonicity h 0 y)

def equiv_structure (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ dense_subring_structure_construction h (y + c)

variable {h y c c' a b : ℕ}

theorem equiv_structure.mono (ha : equiv_structure h y c a) (hc : c ≤ c') : equiv_structure h y c' a :=
  ha.trans (tower_two_monotone (h + 2) (Nat.add_le_add_left hc y))
theorem equiv_structure.weight_dominate (ha : equiv_structure h y c a) (hb : b ≤ a) : equiv_structure h y c b := hb.trans ha
theorem tower_bound_of_single_exp (ha : a ≤ 2 ^ (y + c)) : equiv_structure h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (nat_le_tower_two (h + 1) _))
theorem tower_bound_large_y (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : equiv_structure h y 0 a :=
  tower_bound_of_single_exp (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem equiv_structure.pow (ha : equiv_structure h y c a) (e : ℕ) : equiv_structure h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_
      (Nat.pow_le_pow_right two_pos (tower_function_add_monotonicity h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem equiv_structure.mul (ha : equiv_structure h y c a) (hb : equiv_structure h y c' b) : equiv_structure h y (max c c' + 2) (a * b) :=
  (equiv_structure.pow (a := 2 ^ 2 ^ dense_subring_structure_construction h (y + max c c')) le_rfl 2).weight_dominate
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem equiv_structure.add (ha : equiv_structure h y c a) (hb : equiv_structure h y c' b) :
    equiv_structure h y (max c c' + 2) (a + b) := by
  refine (equiv_structure.pow (a := 2 ^ 2 ^ dense_subring_structure_construction h (y + max c c')) le_rfl 2).weight_dominate
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem equiv_structure.relation_shift (ha : equiv_structure h y c a) : equiv_structure h (y + c) 0 a := ha

variable (hy : 20 ≤ y) {k : ℕ} (hk : equiv_structure h y 0 k)
include hy hk

omit hy hk

end hydra_growth_complexity_bounds
open hydra_growth_complexity_bounds

end bounded_height_framework.E

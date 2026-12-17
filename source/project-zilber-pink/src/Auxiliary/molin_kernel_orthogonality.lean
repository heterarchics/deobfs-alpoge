module
public import Auxiliary.fintype_sum_closure
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace cone_color_count
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def reindexed_product_function (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma add_first_arg (x x' y : bool_vec n) : molin_kernel_matrix K n (x + x') y = molin_kernel_matrix K n x y * molin_kernel_matrix K n x' y := by
  simp only [molin_kernel_matrix, Pi.add_apply, add_mul, sum_add_distrib, ZMod.val_add, ← pow_add]
  rw [← neg_one_pow_eq_pow_mod_two]
lemma symmetric_cone_color_count_3 (x y : bool_vec n) : molin_kernel_matrix K n x y = molin_kernel_matrix K n y x := by
  simp only [molin_kernel_matrix, mul_comm]
lemma add_second_arg_cone_color_count (x y y' : bool_vec n) : molin_kernel_matrix K n x (y + y') = molin_kernel_matrix K n x y * molin_kernel_matrix K n x y' := by
  rw [symmetric_cone_color_count_3, add_first_arg, symmetric_cone_color_count_3 y, symmetric_cone_color_count_3 y']
lemma is_root_of_unity (x y : bool_vec n) : ∃ b, molin_kernel_matrix K n x y = reindexed_product_function K b := by
  rcases neg_one_pow_eq_or K (∑ i, x i * y i).val with h | h
  exacts [⟨true, h⟩, ⟨false, h⟩]
lemma self_product_is_one (x y : bool_vec n) : molin_kernel_matrix K n x y * molin_kernel_matrix K n x y = 1 := by
  simp only [molin_kernel_matrix, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩
lemma orthogonality_relation_cone_color_count (h2 : (2:K) ≠ 0) (x y : bool_vec n) :
    ∑ t, (2 ^ n)⁻¹ * molin_kernel_matrix K n x t * molin_kernel_matrix K n t y = lift_equiv (x = y) := by
  simp only [mul_assoc, symmetric_cone_color_count_3 _ y, ← add_first_arg, ← mul_sum]
  by_cases hxy : x = y
  · subst hxy
    simp [add_first_arg, self_product_is_one, Fintype.card_fun, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have he : molin_kernel_matrix K n (x + y) (Pi.single i 1) = -1 := by
    simp [molin_kernel_matrix, Pi.single_apply, ZMod.val_one,
      (by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hi]
  have hS := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : bool_vec n)) (molin_kernel_matrix K n (x + y))
  simp only [Equiv.coe_addRight, add_second_arg_cone_color_count, he, mul_neg_one, sum_neg_distrib] at hS
  have : (2:K) * ∑ t, molin_kernel_matrix K n (x + y) t = 0 := by linear_combination -hS
  simp [(mul_eq_zero.mp this).resolve_left h2, lift_equiv, hxy]

end cone_color_count

module
public import Auxiliary.fintype_cone_color_sum
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace cone_color_count
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def sign_of_bool (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma additive_first_arg (x x' y : bool_vec n) : molin_kernel_matrix K n (x + x') y = molin_kernel_matrix K n x y * molin_kernel_matrix K n x' y := by
  have : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  simp only [molin_kernel_matrix, Pi.add_apply, add_mul, sum_add_distrib]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, this, ← neg_one_pow_eq_pow_mod_two]
lemma symmetric_cone_color_count_2 (x y : bool_vec n) : molin_kernel_matrix K n x y = molin_kernel_matrix K n y x := by simp only [molin_kernel_matrix, mul_comm]
lemma additive_second_arg (x y y' : bool_vec n) : molin_kernel_matrix K n x (y + y') = molin_kernel_matrix K n x y * molin_kernel_matrix K n x y' := by
  simp only [symmetric_cone_color_count_2 x, additive_first_arg]
lemma is_sign (x y : bool_vec n) : ∃ b, molin_kernel_matrix K n x y = sign_of_bool K b :=
  (neg_one_pow_eq_or K _).elim (⟨true, ·⟩) (⟨false, ·⟩)
lemma waself_product_one (x y : bool_vec n) : molin_kernel_matrix K n x y * molin_kernel_matrix K n x y = 1 := by
  obtain ⟨b, h⟩ := is_sign (K := K) x y; cases b <;> simp [h, sign_of_bool]
lemma waself_orthonormality (h2 : (2:K) ≠ 0) (x y : bool_vec n) :
    ∑ t, (2 ^ n)⁻¹ * molin_kernel_matrix K n x t * molin_kernel_matrix K n t y = is_unit_of_is_unit_submodule (x = y) := by
  simp only [mul_assoc, ← mul_sum, symmetric_cone_color_count_2 _ y]
  by_cases h : x = y
  · simp [h, waself_product_one, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e : molin_kernel_matrix K n (x + y) (Pi.single i 1) = -1 := by
    have : ∀ a b : ZMod 2, a ≠ b → (a + b).val = 1 := by decide
    simp [molin_kernel_matrix, Pi.single_apply, this _ _ hi]
  have := Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun t => molin_kernel_matrix K n (x + y) t
  simp only [Equiv.coe_addRight, additive_second_arg, e, ← sum_mul] at this
  simp only [← additive_first_arg, h, prop_to_field_indicator_false]
  rw [(mul_eq_zero.1 (show 2 * ∑ t, molin_kernel_matrix K n (x + y) t = 0 by linear_combination -this)).resolve_left
    h2, mul_zero]

end cone_color_count

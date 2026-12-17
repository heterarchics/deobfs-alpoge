module

public import Proofs.zmod_gauss_sum
public import Proofs.unit_quadruple_count

@[expose] public section

namespace ZMod

private lemma gauss_sum_conjugate_as_unit_sum (n : ℕ) [NeZero n] (a b : ZMod n) :
    (starRingEnd ℂ) (zmod_gauss_sum n a b) =
      ∑ x : (ZMod n)ˣ, stdAddChar (-(a * (x : ZMod n) + b * ((x⁻¹ : (ZMod n)ˣ) : ZMod n))) := by
  rw [zmod_gauss_sum, map_sum]
  simp_rw [← AddChar.map_neg_eq_conj]

private lemma gauss_sum_norm_fourth_power_expansion (n : ℕ) [NeZero n] (a b : ZMod n) :
    ((‖zmod_gauss_sum n a b‖ ^ 4 : ℝ) : ℂ) =
      ∑ x : (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ,
        stdAddChar (a * (((x.1 : ZMod n) + (x.2.1 : ZMod n)) -
          ((x.2.2.1 : ZMod n) + (x.2.2.2 : ZMod n)))) *
        stdAddChar (b * ((((x.1⁻¹ : (ZMod n)ˣ) : ZMod n) + ((x.2.1⁻¹ : (ZMod n)ˣ) : ZMod n)) -
          (((x.2.2.1⁻¹ : (ZMod n)ˣ) : ZMod n) + ((x.2.2.2⁻¹ : (ZMod n)ˣ) : ZMod n)))) := by
  have h4 : ((‖zmod_gauss_sum n a b‖ ^ 4 : ℝ) : ℂ) =
      (zmod_gauss_sum n a b * zmod_gauss_sum n a b) *
        ((starRingEnd ℂ) (zmod_gauss_sum n a b) * (starRingEnd ℂ) (zmod_gauss_sum n a b)) := by
    have h := Complex.mul_conj' (zmod_gauss_sum n a b)
    push_cast
    linear_combination (-(zmod_gauss_sum n a b * (starRingEnd ℂ) (zmod_gauss_sum n a b)) -
      (‖zmod_gauss_sum n a b‖ : ℂ) ^ 2) * h
  rw [h4, gauss_sum_conjugate_as_unit_sum, zmod_gauss_sum]
  simp only [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun x₃ _ =>
    Finset.sum_congr rfl fun x₄ _ => ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring


theorem sum_gauss_sum_norm_fourth_power (n : ℕ) [NeZero n] :
    ∑ a : ZMod n, ∑ b : ZMod n, ‖zmod_gauss_sum n a b‖ ^ 4 =
      (n : ℝ) ^ 2 * (unit_quadruples_with_equal_sum_and_inverse_sum (ZMod n)).card := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, gauss_sum_norm_fourth_power_expansion]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul_sum, AddChar.sum_mulShift _ (isPrimitive_stdAddChar n), ZMod.card]
  rw [unit_quadruples_with_equal_sum_and_inverse_sum, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [sub_eq_zero]
  split_ifs <;> simp_all [sq]

end ZMod

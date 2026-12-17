import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.real_place_sign_product

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal Classical in
noncomputable def gauss_sum_component (c : HeckeCharacter K) (a : 𝓞 K) : ℂ :=
  if a = 0 then (if c.modulus = ⊤ then 1 else 0) else c.toFun (span {a}) * real_place_product c.real_infinite_places (a : K)

noncomputable def gauss_sum (c : HeckeCharacter K) : ℂ :=
  (Nat.card (𝓞 K ⧸ c.modulus) : ℂ)⁻¹ * ∑ᶠ x : 𝓞 K ⧸ c.modulus, gauss_sum_component c (Quotient.out x)

open Ideal in
private theorem toFun_span_singleton_eq_val_times_norm (c : HeckeCharacter K) (h : c.modulus = ⊤) {b : 𝓞 K} (hb : b ≠ 0) :
    c.toFun (span {b}) = real_place_product c.real_infinite_places (b : K) := by
  have hm : b - 1 ∈ c.modulus := by rw [h]; exact Submodule.mem_top
  rw [c.map_span b hb hm]
  rfl

omit [NumberField K] in
private theorem coe_ne_zero_of_ne_zero {a : 𝓞 K} (ha : a ≠ 0) : (a : K) ≠ 0 := by
  exact_mod_cast ha

open Ideal Classical in
theorem map_mul_mellin_transform_zeta (c : HeckeCharacter K) (a b : 𝓞 K) : gauss_sum_component c (a * b) = gauss_sum_component c a * gauss_sum_component c b := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      simp only [gauss_sum_component, mul_zero, ite_true]
      split_ifs <;> simp
    · simp only [gauss_sum_component, zero_mul, ite_true, if_neg hb]
      split_ifs with h
      · rw [toFun_span_singleton_eq_val_times_norm c h hb, sign_product_self_eq_one _ (coe_ne_zero_of_ne_zero hb), one_mul]
      · simp
  · by_cases hb : b = 0
    · subst hb
      simp only [gauss_sum_component, mul_zero, ite_true, if_neg ha]
      split_ifs with h
      · rw [toFun_span_singleton_eq_val_times_norm c h ha, sign_product_self_eq_one _ (coe_ne_zero_of_ne_zero ha), mul_one]
      · simp
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      simp only [gauss_sum_component, if_neg ha, if_neg hb, if_neg hab]
      rw [← Ideal.span_singleton_mul_span_singleton, c.map_mul]
      have : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by push_cast; rfl
      rw [this, real_place_product_multiplicative _ (coe_ne_zero_of_ne_zero ha) (coe_ne_zero_of_ne_zero hb)]
      ring

open Ideal Classical in
theorem map_unit_mul (c : HeckeCharacter K) (ε : (𝓞 K)ˣ) (a : 𝓞 K) :
    gauss_sum_component c ((ε : 𝓞 K) * a) = real_place_product c.real_infinite_places ((ε : 𝓞 K) : K) * gauss_sum_component c a := by
  have he : (ε : 𝓞 K) ≠ 0 := Units.ne_zero ε
  by_cases ha : a = 0
  · subst ha
    simp only [gauss_sum_component, mul_zero, ite_true]
    split_ifs with h
    · have h1 := toFun_span_singleton_eq_val_times_norm c h he
      rw [Ideal.span_singleton_eq_top.mpr ε.isUnit, c.map_top] at h1
      rw [← h1, mul_one]
    · simp
  · have h_remainder_6 : (ε : 𝓞 K) * a ≠ 0 := mul_ne_zero he ha
    simp only [gauss_sum_component, if_neg ha, if_neg h_remainder_6]
    rw [Ideal.span_singleton_mul_left_unit ε.isUnit a]
    have : (((ε : 𝓞 K) * a : 𝓞 K) : K) = ((ε : 𝓞 K) : K) * (a : K) := by push_cast; rfl
    rw [this, real_place_product_multiplicative _ (coe_ne_zero_of_ne_zero he) (coe_ne_zero_of_ne_zero ha)]
    ring

open Classical in
theorem map_norm_le_one (c : HeckeCharacter K) (a : 𝓞 K) : ‖gauss_sum_component c a‖ ≤ 1 := by
  unfold gauss_sum_component
  split_ifs with h1 h2
  · simp
  · simp
  · rw [norm_mul, sign_product_norm_eq_one _ (coe_ne_zero_of_ne_zero h1), mul_one]
    exact c.norm_le_one _

open Ideal Classical in
theorem toFun_span_singleton_eq_map_times_norm (c : HeckeCharacter K) {a : 𝓞 K} (ha : a ≠ 0) :
    c.toFun (span {a}) = gauss_sum_component c a * real_place_product c.real_infinite_places (a : K) := by
  simp only [gauss_sum_component, if_neg ha]
  rw [mul_assoc, sign_product_self_eq_one _ (coe_ne_zero_of_ne_zero ha), mul_one]

end mellin_transform_zeta

end invariant_function_structure

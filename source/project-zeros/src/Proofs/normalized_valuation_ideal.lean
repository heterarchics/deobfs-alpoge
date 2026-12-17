import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.character_modulus_values

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Classical in
noncomputable def normalized_valuation_at_ideal (c : HeckeCharacter K) (J : Ideal (𝓞 K)) (x : K) : ℂ :=
  if h : ∃ a : 𝓞 K, (a : K) = x then gauss_sum_component c h.choose / c.toFun J else 0

theorem normalized_valuation_of_integral_element (c : HeckeCharacter K) (J : Ideal (𝓞 K)) (a : 𝓞 K) :
    normalized_valuation_at_ideal c J (a : K) = gauss_sum_component c a / c.toFun J := by
  have h : ∃ b : 𝓞 K, (b : K) = (a : K) := ⟨a, rfl⟩
  have hb : h.choose = a := RingOfIntegers.ext h.choose_spec
  unfold normalized_valuation_at_ideal
  rw [dite_eq_left h, hb]

theorem normalized_valuation_unit_invariance (c : HeckeCharacter K) (J : Ideal (𝓞 K)) (ε : (𝓞 K)ˣ) (x : K) :
    normalized_valuation_at_ideal c J ((ε : 𝓞 K) * x) * real_place_product c.real_infinite_places ((ε : 𝓞 K) : K) = normalized_valuation_at_ideal c J x := by
  have hε : ((ε : 𝓞 K) : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero
  by_cases hx : ∃ a : 𝓞 K, (a : K) = x
  · obtain ⟨a, rfl⟩ := hx
    have e : ((ε : 𝓞 K) : K) * (a : K) = (((ε : 𝓞 K) * a : 𝓞 K) : K) := by push_cast; rfl
    rw [e, normalized_valuation_of_integral_element, normalized_valuation_of_integral_element, map_unit_mul]
    have hs := sign_product_self_eq_one c.real_infinite_places hε
    calc real_place_product c.real_infinite_places ((ε : 𝓞 K) : K) * gauss_sum_component c a / c.toFun J * real_place_product c.real_infinite_places ((ε : 𝓞 K) : K)
        = (real_place_product c.real_infinite_places ((ε : 𝓞 K) : K) * real_place_product c.real_infinite_places ((ε : 𝓞 K) : K)) * gauss_sum_component c a
            / c.toFun J := by ring
      _ = gauss_sum_component c a / c.toFun J := by rw [hs, one_mul]
  · have hx' : ¬ ∃ a : 𝓞 K, (a : K) = (ε : 𝓞 K) * x := by
      rintro ⟨b, hb⟩
      apply hx
      refine ⟨((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b, ?_⟩
      have h1 : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) = 1 := by
        rw [← map_mul (algebraMap (𝓞 K) K), Units.inv_mul, map_one]
      calc ((((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * b : 𝓞 K) : K)
          = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * (b : K) := map_mul (algebraMap (𝓞 K) K) _ _
        _ = (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((ε : 𝓞 K) : K) * x := by rw [hb, mul_assoc]
        _ = x := by rw [h1, one_mul]
    unfold normalized_valuation_at_ideal
    rw [dite_eq_right hx', dite_eq_right hx, zero_mul]

theorem normalized_valuation_mod_ideal_invariance (c : HeckeCharacter K) (J : Ideal (𝓞 K)) {x m : K}
    (hx : x ∈ (J : FractionalIdeal (𝓞 K)⁰ K))
    (hm : m ∈ ((c.modulus * J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) :
    normalized_valuation_at_ideal c J (x + m) = normalized_valuation_at_ideal c J x := by
  obtain ⟨x', mem_coe_ideal, hxe⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hx
  obtain ⟨m', hm', mem_map_witness⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hm
  have hle : c.modulus * J ≤ c.modulus := Ideal.mul_le_left
  have hm1 : m' ∈ c.modulus := hle hm'
  have ex : ((x' : 𝓞 K) : K) = x := hxe
  have e : (((x' + m' : 𝓞 K)) : K) = x + m := by
    rw [← hxe, ← mem_map_witness]
    exact map_add (algebraMap (𝓞 K) K) x' m'
  have hs : (x' + m') - x' ∈ c.modulus := by
    rw [add_sub_cancel_left]
    exact hm1
  rw [← e, ← ex, normalized_valuation_of_integral_element, normalized_valuation_of_integral_element, character_value_respects_modulus_congruence c hs]

theorem normalized_valuation_bounded (c : HeckeCharacter K) (J : Ideal (𝓞 K)) (x : K) :
    ‖normalized_valuation_at_ideal c J x‖ ≤ ‖c.toFun J‖⁻¹ := by
  unfold normalized_valuation_at_ideal
  split_ifs with h
  · rw [norm_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (norm_nonneg _)) (map_norm_le_one c _)
  · rw [norm_zero]
    exact inv_nonneg.2 (norm_nonneg _)

end mellin_transform_zeta

end invariant_function_structure

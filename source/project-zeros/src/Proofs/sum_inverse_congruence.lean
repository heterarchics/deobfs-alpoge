import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.class_group_character

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal in
theorem sum_inverse_congruent_moduli_zero (c : HeckeCharacter K)
    (hc : ∀ a : 𝓞 K, a ≠ 0 → IsCoprime (span {a}) c.modulus → c.toFun (span {a}) = 1)
    (hnp : ¬ c.is_trivial) {ι : Type*} [Fintype ι] (J : ι → (Ideal (𝓞 K))⁰)
    (left_kernel_of_one_minus_eps : Function.Bijective fun i ↦ ClassGroup.mk0 (J i))
    (hcop : ∀ i, IsCoprime (J i : Ideal (𝓞 K)) c.modulus) :
    ∑ i, (c.toFun (J i))⁻¹ = 0 := by
  classical
  let e := Equiv.ofBijective _ left_kernel_of_one_minus_eps
  have key : ∀ I : (Ideal (𝓞 K))⁰, IsCoprime (I : Ideal (𝓞 K)) c.modulus →
      c.toFun I = c.toFun (J (e.symm (ClassGroup.mk0 I))) := by
    intro I hI
    exact class_group_character_well_defined c hc (e.apply_symm_apply (ClassGroup.mk0 I)).symm hI (hcop _)
  obtain ⟨combined_index_type_admissible_pair_data_bundle, hI0, h_coprime_div, kernel_nonzero_2⟩ :
      ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I c.modulus ∧ c.toFun I ≠ 1 := by
    unfold HeckeCharacter.is_trivial at hnp
    push Not at hnp
    exact hnp
  have floor_range_bound : combined_index_type_admissible_pair_data_bundle ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI0
  let ideal_admissible_pair : (Ideal (𝓞 K))⁰ := ⟨combined_index_type_admissible_pair_data_bundle, floor_range_bound⟩
  have hsum : ∑ i, (c.toFun (J i))⁻¹ = ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ :=
    (e.symm.sum_comp (fun i => (c.toFun (J i))⁻¹)).symm
  have hshift : ∀ C : ClassGroup (𝓞 K), c.toFun (J (e.symm (ClassGroup.mk0 ideal_admissible_pair * C))) =
      c.toFun combined_index_type_admissible_pair_data_bundle * c.toFun (J (e.symm C)) := by
    intro C
    have H_product_rule : IsCoprime ((ideal_admissible_pair * J (e.symm C) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) c.modulus := by
      rw [Submonoid.coe_mul]
      exact IsCoprime.mul_left h_coprime_div (hcop _)
    have h1 := key (ideal_admissible_pair * J (e.symm C)) H_product_rule
    have h2 : ClassGroup.mk0 (J (e.symm C)) = C := e.apply_symm_apply C
    rw [map_mul, h2] at h1
    rw [← h1, Submonoid.coe_mul, c.map_mul]
  have hS : ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ =
      (c.toFun combined_index_type_admissible_pair_data_bundle)⁻¹ * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ := by
    calc ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹
        = ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm (ClassGroup.mk0 ideal_admissible_pair * C))))⁻¹ :=
          (Equiv.sum_comp (Equiv.mulLeft (ClassGroup.mk0 ideal_admissible_pair))
            (fun C => (c.toFun (J (e.symm C)))⁻¹)).symm
      _ = ∑ C : ClassGroup (𝓞 K), (c.toFun combined_index_type_admissible_pair_data_bundle)⁻¹ * (c.toFun (J (e.symm C)))⁻¹ := by
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [hshift, mul_inv]
      _ = (c.toFun combined_index_type_admissible_pair_data_bundle)⁻¹ * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ := by
          rw [Finset.mul_sum]
  have hne' : (c.toFun combined_index_type_admissible_pair_data_bundle)⁻¹ ≠ 1 := fun h => kernel_nonzero_2 (inv_eq_one.1 h)
  rw [hsum]
  have h0 : (1 - (c.toFun combined_index_type_admissible_pair_data_bundle)⁻¹) * ∑ C : ClassGroup (𝓞 K), (c.toFun (J (e.symm C)))⁻¹ = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne'
  · exact h

end mellin_transform_zeta

end invariant_function_structure

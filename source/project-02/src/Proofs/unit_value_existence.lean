import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem main_result_implies_unit_value_existence : lattice_axioms_to_unit_value_existence := by
  intro hC L K _ _ _ _ X E hE cone_height_bound P hP
  have hI := hC.valuation_ring_membership
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  set D : divisor_data L K := (2 : ℤ) • X.K + (E + Finsupp.single P 1) with hD
  have hs1 : divisor_data.degree_2 (Finsupp.single P (1 : ℤ) : divisor_data L K) = 1 := by
    simp [divisor_data.degree_2]
  have h_deg_le_e : (2 : ℤ) * genus_2 L K ≤ D.degree_2 := by
    rw [hD, divisor_data.add_is_additive, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, hC.rank_formula_3 L K X, hs1]
    rw [divisor_data.add_is_additive, hC.rank_formula_3 L K X] at cone_height_bound
    linarith
  have hnb := hC.rank_decrease L K D P h_deg_le_e
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : bounded_element_submodule L (D - Finsupp.single P 1) < bounded_element_submodule L D := by
    refine lt_of_le_of_ne (frame_rank_monotone hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra kernel_nonzero
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm kernel_nonzero), sub_zero]
  rw [hQP] at hQ
  have zero_character_bounded_denominator : q ≠ 0 := fun h => hQ (Or.inl h)
  have h_max_lt : P.to_fin_conversion q < -((D - Finsupp.single P 1 : divisor_data L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have independent_on_Z := (P.iff_le_valuation zero_character_bounded_denominator).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h_max_lt
  have h_divisor_2 : D P = 2 * X.K P + 2 := by
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, hP]
    ring
  have hz := P.valuation_uniformizer_val hC.h_val_surjective
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
  obtain ⟨hDz, hK⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hz
  have hw0 : (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero norm_nonneg_z hDz)
  have h_submodule_zero : P.to_fin_conversion (q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2) = 0 := by
    rw [hM L K P _ _ zero_character_bounded_denominator hw0, P.valuation_nat_pow_scales hM (div_ne_zero norm_nonneg_z hDz), P.valuation_div_subtracts hM norm_nonneg_z hDz, hz]
    push_cast
    omega
  have frame_derivative_formula : P.val (q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2) ≠ 0 :=
    (P.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC (mul_ne_zero zero_character_bounded_denominator hw0) (Or.inr h_submodule_zero.ge)).2 h_submodule_zero
  refine ⟨(P.val (q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2))⁻¹ • q, Submodule.smul_mem _ _ hqm, ?_⟩
  rw [smul_mul_assoc, P.smul_fst_commutes hC _ (Or.inr h_submodule_zero.ge), inv_mul_cancel₀ frame_derivative_formula]

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

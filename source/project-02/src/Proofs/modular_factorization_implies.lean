import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem implies_conclusion_d_proof : prop_full_chain_to_conclusion := by
  intro G h_intro_8 h_cond_3 h_span_ideal hU L Ω F _ _ _ _ _ _ t hB X b S M hM β a ha
  have hC := G.def_X
  have hR := G.combined_axioms.mean L Ω t hB
  have hV := hM.tocompatible_valuation_axioms
  have g1 := fun i => ((h_intro_8 L Ω F t hB X b).2 S M.tovaluation_reduction_data_reduced_basis_valuation hV i).2.1
  have h_nat_cast_le := (h_cond_3 L Ω F t hB X b S M hM β).2.2.1
  obtain ⟨thue_siegel_alternative_with_bad_reduction, thue_siegel_alternative_with_valuation_exponents, h_siegel_exponent⟩ := h_span_ideal L Ω F t hB X b S M hM β
  obtain ⟨m, m1, double_poly_map⟩ := h_siegel_exponent a ha
  have p0 : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ξ hξ => zpow_ne_zero _ fun h => by simpa [h] using (thue_siegel_alternative_with_bad_reduction ξ (m1 ξ hξ)).1
  generalize hp : m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at double_poly_map p0
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at h_nat_cast_le
  have pair_zero_eq_encode_decode_state := div_ne_zero ha p0
  have f1 : ∀ x, M.Over x β → x.to_fin_conversion (a / p) = 0 := fun x hx => by rw [x.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio ha p0, (double_poly_map x hx).2, sub_self]
  obtain ⟨c, c0, hc⟩ := hV.unique_threshold_index (g1 β.1) pair_zero_eq_encode_decode_state
  have drop_first_var_aeval : β ∉ S.count_in_N → β.2.to_fin_conversion (M.red β.1 (c • (a / p))) = 0 := fun hβ => by
    have := hM.fiber_weight_equals_sum hC hR g1 β pair_zero_eq_encode_decode_state
    rw [if_neg hβ, add_zero, hV.order_unfold hC hR _ hc] at this
    exact this.symm.trans (finitely_supported_sum_vanishes f1)
  generalize hk : β.2.to_fin_conversion (M.red β.1 (c • (a / p))) = k at drop_first_var_aeval
  have S_k : M.v β.1 (M.par β ^ k) = 1 := by rw [map_zpow₀, h_nat_cast_le, one_zpow]
  have u1 : M.v β.1 (c • (a / p) / M.par β ^ k) = 1 := by rw [map_div₀, hc, S_k, div_one]
  have witt_vector_generator_root_height_bounds_3_2 : β.2.to_fin_conversion (M.red β.1 (c • (a / p) / M.par β ^ k)) = 0 := by
    rw [hV.red_div hc.le S_k, β.2.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hV.red_ne_zero_iff_val_eq_one hc.le).mp hc) ((hV.red_ne_zero_iff_val_eq_one S_k.le).mp S_k),
      hV.valuation_pow_unit h_nat_cast_le, β.2.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hV.red_ne_zero_iff_val_eq_one h_nat_cast_le.le).mp h_nat_cast_le), (hM.par β).2.1, hk, mul_one, sub_self]
  have relative_measure_of_cell_submodule := (β.2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC ((hV.red_ne_zero_iff_val_eq_one u1.le).mp u1) (.inr witt_vector_generator_root_height_bounds_3_2.ge)).mpr witt_vector_generator_root_height_bounds_3_2
  have l1 := β.2.val_reduction_step hC (a := M.red β.1 (c • (a / p) / M.par β ^ k)) (.inr witt_vector_generator_root_height_bounds_3_2.ge)
  generalize β.2.val (M.red β.1 (c • (a / p) / M.par β ^ k)) = l at relative_measure_of_cell_submodule l1
  have lb := b.b_algebraMap_ne_zero (inv_ne_zero relative_measure_of_cell_submodule)
  have binomial_gap_polynomial : algebraMap L Ω l⁻¹ ≠ 0 := (map_ne_zero _).mpr (inv_ne_zero relative_measure_of_cell_submodule)
  refine ⟨(algebraMap L Ω l⁻¹ * c)⁻¹, k, m, _, inv_ne_zero (mul_ne_zero binomial_gap_polynomial c0), drop_first_var_aeval, m1,
    hU L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (c • (a / p) / M.par β ^ k)) (fun x hx => ?_)
      (by rw [hV.val_smul_valuation_order_reduction, lb, u1, one_mul]) ?_, ?_, fun x hx => (double_poly_map x hx).1⟩
  · rw [Algebra.smul_def, x.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base binomial_gap_polynomial,
      x.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio (smul_ne_zero c0 pair_zero_eq_encode_decode_state) (zpow_ne_zero _ x0), Algebra.smul_def,
      x.valuation_algebra_map_smul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.trivial_on_base c0, f1 x hx, x.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio x0]
    by_cases hβ : β ∈ S.count_in_N
    · simp [thue_siegel_alternative_with_valuation_exponents hβ x hx]
    · simp [drop_first_var_aeval hβ]
  · have := β.2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (β.2.zero_algebraMap hC.trivial_on_base l⁻¹) l1
    rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ relative_measure_of_cell_submodule, map_one, ← hV.red_algebraMap_smul lb.le u1.le] at this
  · have := zpow_ne_zero k x0
    rw [hp, smul_div_assoc, smul_smul, mul_smul_comm, inv_smul_smul₀ (mul_ne_zero binomial_gap_polynomial c0)]
    field_simp

end bounded_height_framework.reduced_basis_valuation.modular_action_structure

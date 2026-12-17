import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem opaque_theorem_12 : prop_chain_to_lattice_reduction_valuation_main_results_2 := by
  intro cl hK closed_under_d hL k F _ _ _ _ X i s hs
  have hM := cl.valuation_log_index_multiplicative_height_valuation_decompositio
  have hloc := (hK k F X).1
  have first : ∀ (P : valuation_subring_data_reduced_basis_valuation k F) (e e' : ℤ), s ∈ box (center_subring P e) (center_subring P e') →
      P.upper_tail_sup (e + e' - i * X.K P) (iterated_derivation_tensor_map X.D i s) := by
    intro P e e' height_product_bound_height_invariance_and_dependence
    obtain ⟨z, hz⟩ := cl.h_val_surjective k F P
    have norm_nonneg_z : z ≠ 0 := fun h => by
      rw [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at hz
      exact zero_ne_one hz
    obtain ⟨hDz, hKP⟩ := X.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula P hz
    obtain ⟨frame_derivative_formula, heq⟩ := hL k F X.D (X.D z)⁻¹ (z ^ (-e)) (z ^ (-e')) i s hs
    have house_pow_le_pow_house : ∀ n : ℤ, P.upper_tail_sup (-n) (z ^ (-n)) := fun n => Or.inr (by rw [P.valuation_int_pow_scales hM norm_nonneg_z, hz]; simp)
    have h_tensor_in_box : ((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s ∈ box (center_subring P 0) (center_subring P 0) := by
      refine mul_tmul_mem_box (fun f hf => ?_) (fun f hf => ?_) height_product_bound_height_invariance_and_dependence
      · rw [hloc] at hf ⊢
        simpa using P.field_valuation_mul hM (house_pow_le_pow_house e) hf
      · rw [hloc] at hf ⊢
        simpa using P.field_valuation_mul hM (house_pow_le_pow_house e') hf
    have hreg : P.upper_tail_sup 0 (iterated_derivation_tensor_map ((X.D z)⁻¹ • X.D) i (((z ^ (-e)) ⊗ₜ[k] (z ^ (-e'))) * s)) := by
      refine box_submodule_induction (p := fun t => P.upper_tail_sup 0 (iterated_derivation_tensor_map ((X.D z)⁻¹ • X.D) i t)) (fun f hf g hg => ?_)
        (fun a b ha hb => ?_) h_tensor_in_box
      · rw [iterated_derivation_tmul]
        rw [hloc] at hf hg
        simpa using P.field_valuation_mul hM hf (((closed_under_d k F X P z hz).2 g hg).1 i)
      · rw [map_add]
        exact cl.multiplicative_to_additive_valuation k F P 0 _ _ ha hb
    rw [heq] at hreg
    by_cases hg0 : iterated_derivation_tensor_map X.D i s = 0
    · rw [hg0]
      exact P.zero_base_valuation_arithmetic_laurent_series _
    · refine Or.inr ?_
      have hw0 : (X.D z)⁻¹ ≠ 0 := inv_ne_zero hDz
      have h2 : z ^ (-e) * z ^ (-e') ≠ 0 := mul_ne_zero (zpow_ne_zero _ norm_nonneg_z) (zpow_ne_zero _ norm_nonneg_z)
      have h3 : z ^ (-e) * z ^ (-e') * (X.D z)⁻¹ ^ i ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ hw0)
      have H_product_rule := (P.iff_le_valuation (mul_ne_zero h3 hg0)).1 hreg
      rw [hM k F P _ _ h3 hg0, hM k F P _ _ h2 (pow_ne_zero _ hw0),
        hM k F P _ _ (zpow_ne_zero _ norm_nonneg_z) (zpow_ne_zero _ norm_nonneg_z), P.valuation_int_pow_scales hM norm_nonneg_z, P.valuation_int_pow_scales hM norm_nonneg_z,
        P.valuation_nat_pow_scales hM hw0, P.valuation_inv_negates hM hDz, hz] at H_product_rule
      rw [hKP]
      linarith
  refine ⟨first, fun E E' height_product_bound_height_invariance_and_dependence => ?_⟩
  rw [cl.valuation_ring_membership]
  intro P
  have hLE := ((hK k F X).2 E).1
  have h_k_proj := ((hK k F X).2 E').1
  have hb : s ∈ box (center_subring P (-E P)) (center_subring P (-E' P)) :=
    join_monotone (by rw [hLE]; exact iInf_le _ P) (by rw [h_k_proj]; exact iInf_le _ P) height_product_bound_height_invariance_and_dependence
  refine P.val_mono_valuation_algebraic_properties_3 (le_of_eq ?_) (first P _ _ hb)
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

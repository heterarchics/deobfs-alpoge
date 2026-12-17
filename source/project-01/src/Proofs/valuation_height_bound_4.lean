import Proofs.span_submodule_heights
import Proofs.matrix_log_norm_bound
import Proofs.common_denominator_bound
import Proofs.finite_place_conductor
set_option autoImplicit false

open Module
theorem theta_abelian_variety_heights.P.val (he : theta_abelian_variety_heights.height_logheight_formula) : theta_abelian_variety_heights.reduction_valuation_descent := by
  intro F D fd hD
  have : NumberField F := ⟨⟩
  have hI : theta_abelian_variety_heights.P.matrix_log_norm_product_formula.good_intermediate_field F := fun _ n _ h => theta_abelian_variety_heights.P.rule_entry.norm_embedding_le_one n h
  have hL : theta_abelian_variety_heights.P.matrix_log_norm_product_formula.lattice_reindexing_linear_maps F := fun _ _ h => reduction_valuation_roth.log_height_decomposition_reduction_valuation_roth h
  refine ⟨fun p v h => ?_, fun z m z0 P v ratio_le_sum_cross => ?_⟩
  · obtain ⟨a, π, pi_ne_zero_3, h_valuation_lt_one, b⟩ := theta_abelian_variety_heights.P.matrix_log_norm_product_formula.val (algebraMap F theta_abelian_variety_heights.Q) hI hL hD h
    exact ⟨fun z m => a ⟨z, m⟩, π, π.2, fun e => pi_ne_zero_3 (Subtype.ext e), h_valuation_lt_one, fun z m z0 => b ⟨z, m⟩ fun e => z0 (congrArg Subtype.val e)⟩
  · have k := theta_abelian_variety_heights.P.matrix_log_norm_product_formula.log_val_sum_bound (algebraMap F theta_abelian_variety_heights.Q) hI hL (z := ⟨z, m⟩) (fun e => z0 (congrArg Subtype.val e)) P v ratio_le_sum_cross
    have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
    have e : ![1, z] = algebraMap F theta_abelian_variety_heights.Q ∘ ![1, ⟨z, m⟩] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine k.trans ?_
    rw [e, he (Fin 2) F _ _, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (mul_div_cancel₀ _ n0.ne').ge.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (div_nonneg (Height.logHeight_nonneg _) n0.le))

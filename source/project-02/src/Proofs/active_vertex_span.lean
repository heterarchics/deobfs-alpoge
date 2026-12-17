import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem active_vertex_span_structure_implication : active_vertex_and_span_implies_span_structure := by
  intro G hS h_cond_3 h_span_ideal hR hVx
  have cl := G.def_X
  suffices h : induction_scheme_reduced_basis_valuation fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.to_fin_conversion (M.gen X β) = X.K x) ∧
      M.minimal_bound_implies_main X (-1) β.1 (M.gen X β) = 1 ∧ β.2.to_fin_conversion (M.scaled_reduction X (-1) (M.gen X β) β.1 / S.gen β) = 0 ∧
      (β ∈ S.count_in_N → M.gen X (S.H_dominates_image β) = -M.gen X β ∧ β.2.upper_tail_sup 1 (M.scaled_reduction X (-1) (M.gen X β) β.1 / S.gen β - 1)) by
    refine ⟨fun L Ω F _ _ _ _ _ _ t hB X b S M hM β => ?_, fun L Ω F _ _ _ _ _ _ t hB X b S M hM β =>
      (h L Ω F t hB X b S M hM β).2.2.2⟩
    obtain ⟨h1, h2, h3, h4⟩ := h L Ω F t hB X b S M hM β
    refine ⟨h1, h2, ?_, h3⟩
    by_cases hβ : β ∈ S.count_in_N
    · have := (h L Ω F t hB X b S M hM (S.H_dominates_image β)).2.1
      rwa [(h4 hβ).1, reduction_problem_data.minimal_bound_implies_main, neg_div, Valuation.map_neg] at this
    · rwa [S.not_mem_ramification_iff_fixed.1 hβ]
  intro L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hV := hM.tocompatible_valuation_axioms
  have basic : ∀ γ : S.dependent_pair_type, M.v γ.1 (X.D (M.par γ) / X.D (M.z γ.1)) = 1 := fun γ => by
    obtain ⟨h1, -, h2⟩ := hVx L Ω F t hB X b S M hM γ.1
    rw [map_div₀, (h1 _ (hM.par γ).1.2.1 fun c hc => ?_).2, div_self (by simpa using h2)]
    exact ((S.X γ.1).frame_derivative_nonzero_at_root_reduced_basis_valuation cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value γ.2 (hM.par γ).2.1) (by simp [hc])
  have hD : ∀ γ : S.dependent_pair_type, X.D (M.par γ) ≠ 0 := fun γ h => by simpa [h] using basic γ
  obtain ⟨co, -, v1, -⟩ := h_cond_3 L Ω F t hB X b S M hM β
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at v1
  have hn : M.v β.1 (if β ∈ S.count_in_N then M.par β else 1) = 1 := by split_ifs <;> simp [v1]
  have e : M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ) =
      (if β ∈ S.count_in_N then M.par β else 1) / (X.D (M.par β) / X.D (M.z β.1)) := by
    rw [reduction_problem_data.gen, zpow_neg_one, div_inv_eq_mul, div_div_eq_mul_div, div_mul_eq_mul_div]
  have ho := (hM.par β).2.1
  have hu := β.2.valuation_uniformizer_val cl.h_val_surjective
  have hu0 := β.2.valuation_uniformizer_is_nonzero cl.h_val_surjective
  have hr0 : M.red β.1 (M.par β) ≠ 0 := (hV.red_ne_zero_iff_val_eq_one v1.le).1 v1
  obtain ⟨d1, ceiling_quotient_formula⟩ := (S.X β.1).frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula β.2 ho
  have hrf : M.scaled_reduction X (-1) (M.gen X β) β.1 =
      (if β ∈ S.count_in_N then M.red β.1 (M.par β) else 1) / (S.X β.1).D (M.red β.1 (M.par β)) := by
    rw [reduction_problem_data.scaled_reduction, e, hV.red_div hn.le (basic β), ← hR L Ω F t hB X b S M hM β.1 _ v1.le, reduction_problem_data.scaled_reduction, zpow_one]
    split_ifs <;> simp [hV.red_one_eq_one]
  obtain ⟨-, hcusp, hgen, -⟩ := hS L S
  have kernel_nonzero : M.scaled_reduction X (-1) (M.gen X β) β.1 ≠ 0 := by
    rw [hrf]
    split_ifs <;> simp [hr0, d1]
  have add_order_eq_n : β.2.to_fin_conversion (M.scaled_reduction X (-1) (M.gen X β) β.1 / S.gen β) = 0 := by
    rw [β.2.valuation_div_subtracts cl.valuation_log_index_multiplicative_height_valuation_decompositio kernel_nonzero (hgen β).1, (hgen β).2, hcusp, hrf, ceiling_quotient_formula]
    split_ifs
    · rw [β.2.valuation_div_subtracts cl.valuation_log_index_multiplicative_height_valuation_decompositio hr0 d1, ho]
      ring
    · rw [one_div, β.2.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio d1]
      ring
  refine ⟨fun x hx => ?_, by rw [reduction_problem_data.minimal_bound_implies_main, e, map_div₀, hn, basic, div_one], add_order_eq_n, fun hβ => ⟨?_, ?_⟩⟩
  · have := cl.frame_k_formula Ω F X x _ (co x hx).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [this, reduction_problem_data.gen]
    split_ifs with hβ
    · rw [x.valuation_div_subtracts cl.valuation_log_index_multiplicative_height_valuation_decompositio hx0 (hD β), (h_span_ideal L Ω F t hB X b S M hM β).2.1 hβ x hx, zero_sub]
    · rw [one_div, x.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio (hD β)]
  · obtain ⟨c, -, -, hc⟩ := (hM.par β).2.2 hβ
    have := congrArg X.D hc
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul] at this
    rw [reduction_problem_data.gen, reduction_problem_data.gen, if_pos hβ, if_pos (S.action_membership_equiv.2 hβ), ← neg_div, div_eq_div_iff (hD _) (hD _)]
    linear_combination this
  · have h1 := cl.residue_log_deriv L _ (S.X β.1) β.2 _ hr0
    rw [cl.frame_eval_formula L _ (S.X β.1) β.2 _ _ hu (Or.inr (by rw [β.2.valuation_div_subtracts cl.valuation_log_index_multiplicative_height_valuation_decompositio d1 hr0, ho, ceiling_quotient_formula]; omega)), ho] at h1
    have h2 : (M.scaled_reduction X (-1) (M.gen X β) β.1 / S.gen β)⁻¹ = (S.X β.1).D (M.red β.1 (M.par β)) / M.red β.1 (M.par β) *
        β.2.frame_K_of_other_place / (S.X β.1).D β.2.frame_K_of_other_place := by
      rw [hrf, galois_frame_structure.gen, if_pos hβ, if_pos hβ, inv_div, div_eq_mul_inv, inv_div]
      ring
    have h3 := β.2.val_reduction_step cl (β.2.integral_inv_of_unit_residue cl (div_ne_zero kernel_nonzero (hgen β).1) add_order_eq_n)
    rw [congrArg β.2.val h2, h1, Int.cast_one, map_one] at h3
    simpa only [inv_inv] using β.2.principal_congruent_one_inv_congruent_one cl h3

end bounded_height_framework.reduced_basis_valuation.modular_action_structure

import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem local_ring_membership_condition_holds_valuation_implication_chain_3 : prop_c_alias_implication := by
  intro G h_cond_3 h_span_ideal hFa L Ω F _ _ _ _ _ _ t hB X b S M hM β w hw hO
  have key : ∀ γ : S.dependent_pair_type, (∀ a ∈ M.computable_with_exp_bound γ, w a ≤ 1) → w (M.par γ) = 1 → w = M.v γ.1 := by
    intro γ reg_apply hx
    obtain ⟨-, -, h_nat_cast_le, -⟩ := h_cond_3 L Ω F t hB X b S M hM γ
    obtain ⟨thue_siegel_alternative_with_bad_reduction, -, -⟩ := h_span_ideal L Ω F t hB X b S M hM γ
    apply Valuation.ext
    intro a
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
    obtain ⟨e, k, m, u, -, -, hm, hu, hau, -⟩ := hFa L Ω F t hB X b S M hM γ a ha
    have hw1 : w (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, hx, one_zpow, one_mul, hu.one_val_eq_one G.def_X w reg_apply, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, Valuation.map_sub_eq_of_lt_left, hx, one_zpow]
      rw [hw, hx]
      exact (hm ξ hξ).1
    have hv1 : M.v γ.1 (M.par γ ^ k * m.prod (fun ξ j => (M.par γ - algebraMap Ω F ξ) ^ j) * u) = 1 := by
      rw [map_mul, map_mul, map_zpow₀, h_nat_cast_le, one_zpow, one_mul, (hu.2 γ (Set.mem_insert _ _)).1, mul_one,
        Finsupp.prod, map_prod]
      refine Finset.prod_eq_one fun ξ hξ => ?_
      rw [map_zpow₀, (thue_siegel_alternative_with_bad_reduction ξ (hm ξ hξ)).1, one_zpow]
    rw [hau, Algebra.smul_def, map_mul w, map_mul (M.v γ.1), hw1, hv1, hw, hM.ext]
  by_cases hx : w (M.par β) = 1
  · exact Or.inl (key β hO hx)
  have hxl : w (M.par β) < 1 := lt_of_le_of_ne (hO _ (hM.par β).1) hx
  have h_key_input : M.par (S.H_dominates_image β) ∈ M.computable_with_exp_bound β := by rw [← M.module_map_invariance β]; exact (hM.par (S.H_dominates_image β)).1
  by_cases hy : w (M.par (S.H_dominates_image β)) = 1
  · refine Or.inr (Or.inl (key (S.H_dominates_image β) ?_ hy))
    rw [M.module_map_invariance β]
    exact hO
  · exact Or.inr (Or.inr ⟨hxl, lt_of_le_of_ne (hO _ h_key_input) hy⟩)

end bounded_height_framework.reduced_basis_valuation.modular_action_structure

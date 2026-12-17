import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem conjunction_of_eight_conditions_holds : implication_chain_to_from_seven_hypotheses := by
  intro G hS hG hD hV hL h_sigma_eval_sub L Ω F _ _ _ _ _ _ t hB X b S M hM
  have g := fun i => (hG L Ω F t hB X b).2 S _ hM.tocompatible_valuation_axioms i
  refine ⟨hM.tocompatible_valuation_axioms, fun i => (g i).2.1, fun i => (G.val_ev_dominated_by_const L Ω F t hB b _ _ (g i).1).2.1,
    fun β => (hV L Ω F t hB X b S M hM β).1, fun β => (hV L Ω F t hB X b S M hM β).2, hL L Ω F t hB X b S M hM,
    hM.slope, hM.par, hM.centre, ?_, hD L Ω F t hB X b S M hM⟩
  have h : ∑ i, S.d i = 2 * genus_2 Ω F - 2 := h_sigma_eval_sub L Ω F t hB X b S M hM
  simp only [(hS L S).1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, S.sum_vals_eq_card,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  unfold galois_frame_structure.n
  omega

end bounded_height_framework.reduced_basis_valuation.modular_action_structure

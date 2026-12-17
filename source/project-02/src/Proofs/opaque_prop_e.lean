import Proofs.valuation_reduction_bounds
import Proofs.valuation_order_reduction
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.modular_action_structure

open Module
open scoped NNReal Classical

theorem opaque_prop_e_holds : prop_i_field_extension_valuation := by
  intro G hS hG const_fn_bound hO L Ω F _ _ _ _ _ _ t hB X b S M hM
  have cl := G.def_X
  have hV := hM.tocompatible_valuation_axioms
  obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
  have hz : ∀ i, X.D (M.z i) ^ (-1 : ℤ) ≠ 0 := fun i => zpow_ne_zero _ (h1 _ _ (h2 S _ hV i).1).1
  choose c _ hc using fun i => hV.unique_threshold_index (h2 S _ hV i).2.1 (hz i)
  have h0 : ∀ i, M.red i (c i • X.D (M.z i) ^ (-1 : ℤ)) ≠ 0 := fun i => (hV.red_ne_zero_iff_val_eq_one (hc i).le).1 (hc i)
  let E : ∀ i, divisor_data L (S.K i) := fun i => property_closed_under_division L (M.red i (c i • X.D (M.z i) ^ (-1 : ℤ))) + ((S.X i).K + S.indicator_divisor i)
  have key : ∀ β : S.dependent_pair_type, M.v β.1 (c β.1 • M.gen X β) = 1 ∧ β.2.to_fin_conversion (M.red β.1 (c β.1 • M.gen X β)) = E β.1 β.2 := by
    intro β
    obtain ⟨-, g1, -, g2⟩ := const_fn_bound L Ω F t hB X b S M hM β
    obtain ⟨galois_factor_multiplicative, analytic_zeta_polynomial_dependence_result⟩ := (hS L S).2.2.1 β
    have e : c β.1 • M.gen X β = c β.1 • X.D (M.z β.1) ^ (-1 : ℤ) * (M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ)) := by
      rw [smul_mul_assoc, mul_div_cancel₀ _ (hz _)]
    have integer_null_vector_existence_result : M.scaled_reduction X (-1) (M.gen X β) β.1 ≠ 0 := (hV.red_ne_zero_iff_val_eq_one g1.le).1 g1
    rw [β.2.valuation_div_subtracts cl.valuation_log_index_multiplicative_height_valuation_decompositio integer_null_vector_existence_result galois_factor_multiplicative, sub_eq_zero] at g2
    refine ⟨by rw [e, map_mul, hc, one_mul]; exact g1, ?_⟩
    rw [e, hV.cast_zmod_mul _ _ _ (hc _).le g1.le, Finsupp.add_apply, Finsupp.add_apply, valuation_agrees_with cl.valuation_finite_support_3 (h0 _),
      ← analytic_zeta_polynomial_dependence_result, ← g2]
    exact cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ (h0 _) integer_null_vector_existence_result
  let φ : S.dependent_pair_type → ℤ := fun β => M.ef β X.K - E β.1 β.2
  have up : ∀ β, ∑ᶠ (x) (_ : M.Over x β), x.to_fin_conversion (M.gen X β) =
      M.ef β X.K + if β ∈ S.count_in_N then M.ef (S.H_dominates_image β) X.K else 0 := fun β => by
    rw [← M.over_sum_eq_components]
    exact finsum_congr fun x => finsum_congr fun hx => (const_fn_bound L Ω F t hB X b S M hM β).1 x hx
  have smooth : ∀ β ∉ S.count_in_N, φ β = 0 := fun β hβ => by
    have := hM.slope β _ _ (c β.1) (key β).1 (by rw [S.not_mem_ramification_iff_fixed.1 hβ]; exact (key β).1)
    rw [up, if_neg hβ, if_neg hβ, (key β).2] at this
    simp only [φ]
    omega
  have node : ∀ β ∈ S.count_in_N, φ β + φ (S.H_dominates_image β) = 0 := fun β hβ => by
    have e : -c (S.H_dominates_image β).1 • M.gen X β = c (S.H_dominates_image β).1 • M.gen X (S.H_dominates_image β) := by
      rw [(hO L Ω F t hB X b S M hM β hβ).1, neg_smul, smul_neg]
    have := hM.slope β _ _ (-c (S.H_dominates_image β).1) (key β).1 (e ▸ (key _).1)
    rw [up, if_pos hβ, if_pos hβ, (key β).2, e, (key _).2] at this
    simp only [φ]
    omega
  let T : Finset S.dependent_pair_type := S.count_in_N ∪ (X.K.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)
  have s1 := M.total_degree_eq_sum_components X.K T fun x hx =>
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
  have s2 := S.sum_support_eq_finset_sum E T fun i P h => Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩))
  have main_theorem_chain_2_main_implication_chains : ∑ β ∈ S.count_in_N, φ β = ∑ β ∈ T, φ β := Finset.sum_subset Finset.subset_union_left fun β _ h => smooth β h
  have main_theorem_chain_3_main_implication_chains := Finset.sum_eq_zero node
  rw [Finset.sum_add_distrib, S.sum_reindex_eq, main_theorem_chain_2_main_implication_chains, Finset.sum_sub_distrib, ← s1, ← s2, cl.rank_formula_3] at main_theorem_chain_3_main_implication_chains
  have hypotheses_implication_chain : ∑ i, (E i).degree_2 = ∑ i, S.d i := Finset.sum_congr rfl fun i _ => by
    rw [divisor_data.add_is_additive, cl.valuation_sep _ _ _ (h0 i), zero_add]
    rfl
  change ∑ i, S.d i = 2 * genus_2 Ω F - 2
  omega

end bounded_height_framework.reduced_basis_valuation.modular_action_structure

import Proofs.integral_value_algebra

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem inter_implication_i_valuation_implication_chains_3 : inter_implication_i_valuation_implication_chains_2 := by
  intro k hF hN hA L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc hcs
  obtain ⟨h0, h1⟩ := hA L Ω F t ht ι s hs0 J κ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  have h := k.local_existence_main ht
  have hp : ∀ (x : valuation_subring_data_reduced_basis_valuation Ω F) (a : F), a ≠ 0 →
      has_integral_value (fun b : ring_hom_data L t => neg_log (b.1 (x.val (a / x.frame_K_of_other_place ^ x.to_fin_conversion a)))) 0 :=
    fun x a ha => h.product _ (normalized_element_properties k.def_X x ha).2.2
  have e := has_integral_value.le h
    ((has_integral_value.growth_bound_finset_sum h E.support fun x _ => ((hp x σ hσ.1).sub_2 h (integral_of_log_derivative_bound hF ht hs0 x)).has_integral_value_smul h (E x)).add h
      (has_integral_value.lift_right_mul_const h ((neg_low_s Ω s).degree_2 : ℝ) ⟨hcs, rfl⟩))
    ((has_integral_value.growth_bound_finset_sum h (valuation_sum_construction Ω s σ).support fun x _ => ((hp x φ hφ).sub_2 h (has_integral_value.growth_bound_finset_sum h Finset.univ fun j _ =>
      (integral_of_log_derivative_bound hF ht (hs' j).1 x).has_integral_value_smul h (m j))).has_integral_value_smul h (valuation_sum_construction Ω s σ x)).add h
      ((integral_of_sigma_evaluation k hN ht hs0 hσ.1 hσ.2.1).lift_right_mul_const h ((∑ j, m j * (neg_low_s Ω (s' j)).degree_2 : ℤ) : ℝ))) h1
  refine ⟨h0, le_of_eq_of_le (by simp [Finsupp.sum]) (e.trans_eq ?_)⟩
  simp only [color_count, Finsupp.sum, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Int.cast_sum, Int.cast_mul,
    zero_sub, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

end bounded_height_framework.scheme_height_bounds.Inter

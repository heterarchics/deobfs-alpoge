import Proofs.valuation_log_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem inter_implication_k_valuation_implication_chains_3 : inter_implication_k_valuation_implication_chains_2 := by
  intro k hF hP hG L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Z morphism_evaluation_at_points
  have hC := k.def_X
  have := ht.valuation_field_infinite
  obtain ⟨Φ, hs⟩ := exists_finset_satisfying hs0
  obtain ⟨-, -, -, pair_four_eq_and, -⟩ := hF L Ω F t ht ι s hs0
  obtain ⟨Z₁, a1, a2⟩ := hG L Ω F t ht ι s hs0 Φ ∅ hs
  obtain ⟨l₁, h₁⟩ := hP L ι (Z ∪ Z₁) (by simp [morphism_evaluation_at_points, a1])
  obtain ⟨⟨n₁, -⟩, -⟩ := a2 l₁ fun z hz => h₁ z (Finset.mem_union_right _ hz)
  obtain ⟨Z₂, exponential_size_bound, product_le_exponential⟩ := hG L Ω F t ht ι s hs0 Φ (valuation_sum_construction Ω s (linear_combination_valuation_implication_chains Ω s l₁)).support hs
  obtain ⟨l₂, h₂⟩ := hP L ι Z₂ exponential_size_bound
  obtain ⟨⟨n₂, m₂, -⟩, hd⟩ := product_le_exponential l₂ h₂
  have p₂ := (pair_four_eq_and _ n₂).2.1 m₂
  by_cases h0 : valuation_sum_construction Ω s (linear_combination_valuation_implication_chains Ω s l₁) = 0
  · exact ⟨l₁, fun z hz => h₁ z (Finset.mem_union_left _ hz), n₁, fun y => by simp [h0]⟩
  have hu0 := div_ne_zero n₁ n₂
  have hu : ∀ y : valuation_subring_data_reduced_basis_valuation Ω F, y.to_fin_conversion (linear_combination_valuation_implication_chains Ω s l₁ / linear_combination_valuation_implication_chains Ω s l₂) =
      valuation_sum_construction Ω s (linear_combination_valuation_implication_chains Ω s l₁) y - valuation_sum_construction Ω s (linear_combination_valuation_implication_chains Ω s l₂) y := fun y => by
    simp [valuation_sum_construction, y.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio n₁ n₂, valuation_agrees_with hC.valuation_finite_support_3 n₁, valuation_agrees_with hC.valuation_finite_support_3 n₂]
  have hc0 : ∀ (y : valuation_subring_data_reduced_basis_valuation Ω F) (c : Ω), y.to_fin_conversion (algebraMap Ω F c) = 0 := fun y c => by
    rcases eq_or_ne c 0 with rfl | h
    · rw [map_zero, y.valuation_alt_zero_maps_to_zero]
    · exact hC.trivial_on_base Ω F y c h
  have hnc : ∀ c, linear_combination_valuation_implication_chains Ω s l₁ / linear_combination_valuation_implication_chains Ω s l₂ ≠ algebraMap Ω F c := fun c h => h0 (Finsupp.ext fun y => by
    by_contra hy
    have := hu y
    rw [h, hc0, hd y (Finsupp.mem_support_iff.2 hy), sub_zero] at this
    exact hy this.symm)
  obtain ⟨D, hD⟩ := hC.exists_derivation_unit Ω F _ hnc
  let X : Frame Ω F := ⟨_, D, hD⟩
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((Z.image fun z => l₁ ⬝ᵥ z / l₂ ⬝ᵥ z) ∪
    (X.K.support.image fun y => y.val X.x).preimage (algebraMap L Ω) (algebraMap L Ω).injective.injOn)
  have e : linear_combination_valuation_implication_chains Ω s (l₁ - c • l₂) = (X.x - card_le_pow_self Ω c) * linear_combination_valuation_implication_chains Ω s l₂ := by
    rw [sub_mul, div_mul_cancel₀ _ n₂]
    simp [linear_combination_valuation_implication_chains, card_le_pow_self, sub_mul, Finset.mul_sum, mul_assoc]
  have hx := sub_ne_zero.2 (hnc (algebraMap L Ω c))
  refine ⟨l₁ - c • l₂, fun z hz h => hc (Finset.mem_union_left _ (Finset.mem_image.2 ⟨z, hz, ?_⟩)),
    e ▸ mul_ne_zero hx n₂, fun y => ?_⟩
  · rw [sub_dotProduct, smul_dotProduct, sub_eq_zero, smul_eq_mul] at h
    have := h₁ z (Finset.mem_union_left _ hz)
    rw [h] at this ⊢
    exact mul_div_cancel_right₀ _ (right_ne_zero_of_mul this)
  have e1 : valuation_sum_construction Ω s (linear_combination_valuation_implication_chains Ω s (l₁ - c • l₂)) y = y.to_fin_conversion (X.x - card_le_pow_self Ω c) + valuation_sum_construction Ω s (linear_combination_valuation_implication_chains Ω s l₂) y := by
    rw [e, valuation_sum_construction, valuation_sum_construction, Finsupp.add_apply, Finsupp.add_apply, valuation_agrees_with hC.valuation_finite_support_3 (mul_ne_zero hx n₂),
      valuation_agrees_with hC.valuation_finite_support_3 n₂, hC.valuation_log_index_multiplicative_height_valuation_decompositio Ω F y _ _ hx n₂, add_assoc]
  rw [e1]
  rcases (show (0 : ℤ) ≤ _ from p₂ y).eq_or_lt with h | h
  · by_contra h1
    have h2 := (k.kappa_formula Ω F X y).2.2 1 (-algebraMap L Ω c) one_ne_zero
    rw [one_smul, map_neg, ← sub_eq_add_neg] at h2
    refine hc (Finset.mem_union_right _ (Finset.mem_preimage.2 (Finset.mem_image.2 ⟨y, Finsupp.mem_support_iff.2 ?_,
      y.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (Or.inr ?_)⟩)))
    · unfold card_le_pow_self at h1
      omega
    · unfold card_le_pow_self at h1
      omega
  · have h1 : valuation_sum_construction Ω s (linear_combination_valuation_implication_chains Ω s l₁) y = 0 := by_contra fun h' => h.ne' (hd y (Finsupp.mem_support_iff.2 h'))
    have h2 := hu y
    rw [sub_eq_add_neg, card_le_pow_self, ← map_neg, y.valuation_of_sum_dominated hC hu0 (by rw [hc0]; omega)]
    omega

end bounded_height_framework.scheme_height_bounds.Inter

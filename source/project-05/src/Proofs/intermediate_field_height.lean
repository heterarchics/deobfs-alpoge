module
public import Proofs.unit_equation_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Module

private lemma intermediate_field_finite_dim_bound (F : Type) [Field F] [NumberField F]
    (K : IntermediateField ℚ F) : FiniteDimensional ℚ K ∧ finrank ℚ K ≤ finrank ℚ F :=
  ⟨inferInstance, LinearMap.finrank_le_finrank_of_injective
    (f := (IntermediateField.val K).toLinearMap) Subtype.val_injective⟩

private lemma finite_order_preserved_under_inclusion {F : Type} [Field F] [NumberField F]
    {K : IntermediateField ℚ F} {z : K} (hz : IsOfFinOrder z) : IsOfFinOrder (z : F) := by
  rw [isOfFinOrder_iff_pow_eq_one] at hz ⊢
  obtain ⟨m, hm, obtain_decomp⟩ := hz
  exact ⟨m, hm, by rw [← IntermediateField.coe_pow, obtain_decomp, IntermediateField.coe_one]⟩

theorem unit_equation_from_height_invariant : prop_of_valuation_height_bounds_5_3 := by
  intro C hH hC d F _ _ hF a b x y ha hb n hn heq
  set K := IntermediateField.adjoin ℚ ({a, b, x, y} : Set F)
  obtain ⟨hfin, hle⟩ := intermediate_field_finite_dim_bound F K
  have : NumberField K := ⟨⟩
  set a' : K := ⟨a, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  set b' : K := ⟨b, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  set x' : K := ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  set y' : K := ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hgen : IntermediateField.adjoin ℚ ({a', b', x', y'} : Set K) = ⊤ := by
    apply IntermediateField.lift_injective K
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    simp only [Set.image_insert_eq, Set.image_singleton, a', b', x', y', K]
  have hypotheses_imply_all_satisfying : ht a' = ht a := (hH K F a').symm
  have product_valuation_bound_relation_valuation_construction : ht b' = ht b := (hH K F b').symm
  have ha' : a' ≠ 0 := fun h => ha (congrArg Subtype.val h)
  have hb' : b' ≠ 0 := fun h => hb (congrArg Subtype.val h)
  have heq' : a' * x' ^ n + b' * y' ^ n = 1 := Subtype.ext (by simpa [a', b', x', y'] using heq)
  rcases hC d K (hle.trans hF) a' b' x' y' hgen ha' hb' n (by rwa [hypotheses_imply_all_satisfying, product_valuation_bound_relation_valuation_construction]) heq' with
    h | ⟨hx, hy⟩
  · left
    simpa [a', b', x', y'] using congrArg Subtype.val h
  · exact Or.inr ⟨finite_order_preserved_under_inclusion hx, finite_order_preserved_under_inclusion hy⟩

end valuation_height_bounds_4

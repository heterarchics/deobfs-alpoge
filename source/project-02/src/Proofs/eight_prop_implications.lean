import Proofs.valuation_independence
import Proofs.valuation_size_bounds

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module
open scoped NNReal

theorem main_result_eight_implication_chain : alternative_eight_prop_implication_chain := by
  intro hA hP hD hH hR hW hB F M _ _ _ _ _ fg P N H Z ε hε normalized_j_derivative_factor h
  obtain ⟨_ | r, x, hx⟩ := (hR F M).1 fg
  · refine ⟨0, 1, one_ne_zero, fun v frame_derivative_formula => ?_⟩
    have := hx.fin
    rw [Set.range_eq_empty, adjoin_empty] at this
    have : FiniteDimensional F M := .trans F (⊥ : IntermediateField F M) M
    have e : size (fun i => v (id i)) Z = 1 := le_antisymm (size_le_iff.2 ⟨le_rfl, fun z _ => by
      rcases eq_or_ne z 0 with rfl | z0
      exacts [by simp, ((hA F M v frame_derivative_formula).2 z z0 (Algebra.IsAlgebraic.isAlgebraic z)).le]⟩) (size_L_at_least_one _ _)
    simp only [zero_smul, zero_sub, Pi.neg_apply, norm_of_finset, e]
    simp
  obtain ⟨l, X, W, c⟩ := hB F M r x hx
  obtain ⟨P', -, p, nonvanishing_product_lambda_action_and_filtration⟩ := hP M P H
  obtain ⟨N', -, q, denominator_bound_bound_expression_positivity⟩ := hP M N H
  obtain ⟨n, hn⟩ := hW _ _ _ r l X W _ ⟨P', normalized_j_derivative_factor.mono p, rfl⟩ _ ⟨N', normalized_j_derivative_factor.mono q, rfl⟩ _ ⟨H, normalized_j_derivative_factor, rfl⟩ ε hε fun A a => by
    obtain ⟨η, γ, e, g, c⟩ := c A a
    rw [c _ normalized_j_derivative_factor, c _ (normalized_j_derivative_factor.mono p), c _ (normalized_j_derivative_factor.mono q), (hH F M η e).1 _ _ _ nonvanishing_product_lambda_action_and_filtration, (hH F M η e).1 _ _ _ denominator_bound_bound_expression_positivity]
    nlinarith [mul_le_mul_of_nonneg_left (h η e) g.le]
  obtain ⟨a, ha⟩ := hD F M H Z normalized_j_derivative_factor
  refine ⟨a * n, ?_⟩
  have := algebraic_independence_bounding.add (algebraic_independence_bounding.nat_smul hn a) ha
  rwa [nonvanishing_product_lambda_action_and_filtration, denominator_bound_bound_expression_positivity, add_sub_add_right_eq_sub, smul_sub, sub_add_sub_cancel, smul_smul] at this

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain

import Proofs.valuation_ring_integral_order

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field

theorem field_product_formula_result : field_implication_to_valuation_ring_integral_closure_3 := by
  intro _ k K _ _ _ _ g j _ _
  refine ⟨fun y => ⟨fun hy => ?_, fun ⟨f, hf, e⟩ => Algebra.subset_adjoin ⟨f, hf, e⟩⟩, fun P hk hP y hy => ?_⟩
  · induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hx
    | algebraMap a => exact ⟨algebraMap k K a, fun P h _ => h a, j.commutes a⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨f, hf, rfl⟩, h, hh, rfl⟩ := And.intro hx hy
      exact ⟨f + h, fun P a b => P.add_mem _ _ (hf P a b) (hh P a b), map_add j f h⟩
    | mul x y _ _ hx hy =>
      obtain ⟨⟨f, hf, rfl⟩, h, hh, rfl⟩ := And.intro hx hy
      exact ⟨f * h, fun P a b => P.mul_mem _ _ (hf P a b) (hh P a b), map_mul j f h⟩
  · obtain ⟨a, rfl | ha⟩ := exists_element_with_small_valuation_difference j hy
    · exact hk a
    obtain h | h := P.mem_or_inv_mem (y - algebraMap k K a)
    · simpa using P.add_mem _ _ h (hk a)
    · have := hP _ h
      rw [order_neg_of_inverse_valuation_ring_integral_closure] at this
      omega

end bounded_height_framework.height_bound_conjectures_2.Field

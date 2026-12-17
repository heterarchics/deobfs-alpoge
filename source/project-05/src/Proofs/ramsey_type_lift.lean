import Proofs.polynomial_method_bound
import Proofs.bounding_cardinality_ideal
import Proofs.ramsey_density_complexity

namespace bounded_height_framework.hilbert_nullstellensatz_core.field_extension_data

theorem opaque_property_implication (h : cardinality_bounded_property) : tower_data_probabilistic_independence_bounds.main_implication_final := by
  intro F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := bounding_function_construction a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine polynomial_method_bound (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (diagram_energy_bounds ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end bounded_height_framework.hilbert_nullstellensatz_core.field_extension_data

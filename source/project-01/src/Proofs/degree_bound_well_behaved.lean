import Proofs.op_order_isomorphism
import Proofs.prime_valuation_property

namespace bounded_height_framework_2.algebraic_number_theory_minkowski

theorem degree_bound_implies_well_behaved_module : degree_bound_implies_property_algebraic_number_theory_minkowski_2 := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.op_preserves_relation_leq ℓ t X Y, fun ℓ _ _ _ t t' S n h_norm_sq_nonneg hn => h.op_preserves ℓ t t' S n h_norm_sq_nonneg hn,
    fun ℓ y hy => h.prime_valuation_property ℓ y hy⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski

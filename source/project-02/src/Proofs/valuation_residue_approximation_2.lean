import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem is_valuation_residue_field_approximation : norm_product_implies_integral_closure := fun hA L Ω _ _ _ t ht b =>
  ⟨ht.char, ht.l_alg_closed, ht.closed, b.2.1, (hA.mean L Ω t ht).residue b, b.b_exists_lt_one⟩

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

import Proofs.witt_vector_frobenius_product

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace v_poly_map_commutes

theorem witt_coefficient_of_integer (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (i : ℕ) (n : ℤ) :
    frobenius_iterate p i ((n : WittVector p S)) = (n : WittVector p S) :=
  Function.iterate_fixed (map_intCast (WittVector.frobenius (p := p) (R := S)) n) i

end v_poly_map_commutes

theorem v_poly_map_commutes_instance : v_poly_map_commutes := by
  intro p _ ι _ _ dep c K _ z
  unfold witt_product_over_depth product_expansion_from_integer_weights
  refine Finset.prod_congr rfl fun β _ => ?_
  simp only [int_to_witt_vector, v_poly_map_commutes.witt_coefficient_of_integer, map_intCast]

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product

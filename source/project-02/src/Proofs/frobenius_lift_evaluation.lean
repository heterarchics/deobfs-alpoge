import Proofs.witt_vector_frobenius_product
import Proofs.witt_vector_frobenius_3

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction MvPolynomial

theorem eval_commutes_with_frobenius_lift_witt_vector_frobenius_product_3 : eval_commutes_with_frobenius_lift_witt_vector_frobenius_product_2 := by
  intro p _ ι _ _ dep c A _ hp z l i x
  rw [weier_element_commutes_with_algebra_map, Algebra.algebraMap_self, RingHom.id_apply]
  refine witt_congruence_coeff (fun k hk => ?_) x
  rw [WittVector.map_coeff, frobenius_iterated_coeff_in_char_p hp l i hk, RingHom.coe_coe, map_pow, ev_X_eq_phi, frobenius_iterate,
    frobenius_iterate_coefficient hp]
  rfl

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.witt_vector_frobenius_product

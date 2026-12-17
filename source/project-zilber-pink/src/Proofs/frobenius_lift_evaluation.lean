import Proofs.witt_vector_frobenius_product
import Proofs.witt_vector_ghost_components

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction MvPolynomial

theorem eval_commutes_with_frobenius_lift_witt_vector_frobenius_product_3 : eval_commutes_with_frobenius_lift_witt_vector_frobenius_product_2 := by
  intro p _ ι _ _ dep c A _ hp z l i x
  rw [alg_hom_commutes_with_witt_poly, Algebra.algebraMap_self, RingHom.id_apply]
  refine witt_congruence_coeff (fun k hk => ?_) x
  rw [WittVector.map_coeff, coeff_of_when_p_zero hp l i hk, RingHom.coe_coe, map_pow, ev_coeff, frobenius_iterate,
    iterated_frobenius_coefficient hp]
  rfl

end bounded_height_framework.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product

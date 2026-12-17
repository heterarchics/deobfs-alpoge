import Proofs.multivar_poly_aeval_lift

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds.coordinate_ring_property
open D Polynomial

variable {F : Type} [Field F]

private theorem eval_map_aeval_substitution (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    ((local_deriv_bound u v P).map (MvPolynomial.map (algebraMap F L))).eval₂ (MvPolynomial.eval ![x, z]) y =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [local_deriv_bound, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [local_deriv_bound]
theorem lift_eval_inverse_relation (L : Type) [Field L] [Algebra F L] (G : MvPolynomial (Fin 3) F) (u v : F) (x y z : L) :
    gen_element_of_index_schanuel_main_existence (lift L (normalized_aeval G u v)) x y z = (algebraMap F L (MvPolynomial.eval ![u, 1, v] G))⁻¹ *
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] G := by
  unfold gen_element_of_index_schanuel_main_existence lift normalized_aeval
  rw [Polynomial.map_mul, Polynomial.eval₂_mul, eval_map_aeval_substitution, Polynomial.map_C, Polynomial.eval₂_C,
    MvPolynomial.map_C, MvPolynomial.eval_C, map_inv₀]

end bounded_height_framework.diophantine_height_bounds.coordinate_ring_property

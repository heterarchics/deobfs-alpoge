import Proofs.homogeneous_height_lift

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
open bounded_height_framework
open D Polynomial

variable {F : Type} [Field F]

private theorem eval_map_shifted_vars_eq_aeval (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    ((adjoin_subalgebra u v P).map (MvPolynomial.map (algebraMap F L))).eval₂ (MvPolynomial.eval ![x, z]) y =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [adjoin_subalgebra, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [adjoin_subalgebra]

theorem lift_eval_scaling_identity (L : Type) [Field L] [Algebra F L] (G : MvPolynomial (Fin 3) F) (u v : F)
    (x y z : L) :
    tensor_table_evaluate (lift L (normalized_aeval G u v)) x y z = (algebraMap F L (MvPolynomial.eval ![u, 1, v] G))⁻¹ *
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] G := by
  unfold tensor_table_evaluate lift normalized_aeval
  rw [Polynomial.map_mul, Polynomial.eval₂_mul, eval_map_shifted_vars_eq_aeval, Polynomial.map_C,
    Polynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.eval_C, map_inv₀]

end multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds

module
public import Proofs.resultant_height_bounds_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial NumberField

theorem resultant_homogenization_identity_holds : resultant_homogenization_identity := by
  intro F _ _ g a b hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  simp only [bounded_height_framework.height_bound_framework.eval_two_var_poly, homogenize_polynomial_squarefree_value_density_3, MvPolynomial.eval_mul, MvPolynomial.eval_X, map_sum,
    MvPolynomial.eval_C, map_pow, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rw [aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have house_pow_le_pow_house : (b : F) ^ (g.natDegree + 1) = b * b ^ (g.natDegree - i) * b ^ i := by
    rw [mul_assoc, ← pow_add, ← pow_succ']
    congr 1
    omega
  rw [Algebra.smul_def, div_pow, house_pow_le_pow_house]
  field_simp

end bounded_height_framework.squarefree_value_density_3

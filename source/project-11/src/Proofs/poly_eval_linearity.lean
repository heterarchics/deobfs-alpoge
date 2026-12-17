import Proofs.schanuel_height_determinant

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open Polynomial

namespace poly_smul_distrib

theorem poly_scalar_add_distrib {d : ℕ} (c : ℚ) (u u' : Fin d → ℚ) :
    (∑ i, C ((c • u + u') i) * X ^ (i : ℕ)) =
      c • (∑ i, C (u i) * X ^ (i : ℕ)) + ∑ i, C (u' i) * X ^ (i : ℕ) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_add, C_mul, add_mul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_eq_C_mul, mul_assoc]

end poly_smul_distrib

theorem evaluation_linearity_instance : poly_smul_distrib := by
  intro F _ _ d x₀ c u u'
  simp only [witt_vector_height_assembly.hensel_lift_transcendence.ratio_mod_p]
  rw [poly_smul_distrib.poly_scalar_add_distrib, map_add, map_smul, map_add, map_smul, Algebra.smul_def, eq_ratCast]
  ring

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly

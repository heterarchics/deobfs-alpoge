module
public import Proofs.nonarchimedean_height_det

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open Polynomial

namespace poly_smul_distrib

theorem poly_smul_add_distrib {d : ℕ} (c : ℚ) (u u' : Fin d → ℚ) :
    (∑ i, C ((c • u + u') i) * X ^ (i : ℕ)) =
      c • (∑ i, C (u i) * X ^ (i : ℕ)) + ∑ i, C (u' i) * X ^ (i : ℕ) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_add, C_mul, add_mul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_eq_C_mul, mul_assoc]

end poly_smul_distrib

theorem frame_density_bound_linearity : poly_smul_distrib := by
  intro F _ _ d x₀ c u u'
  simp only [bounded_height_framework_2.One.ratio_mod_p]
  rw [poly_smul_distrib.poly_smul_add_distrib, map_add, map_smul, map_add, map_smul, Algebra.smul_def, eq_ratCast]
  ring

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

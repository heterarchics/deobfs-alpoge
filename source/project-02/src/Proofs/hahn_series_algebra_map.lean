import Proofs.hahn_basis_data

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

variable {R : Type} [CommRing R]

theorem hahn_algebra_map_single_zero (a : R) : algebraMap R R⸨X⸩ a = HahnSeries.single 0 a := by
  first
    | rfl
    | (rw [HahnSeries.algebraMap_apply']; simp [HahnSeries.C_apply])
    | simp [HahnSeries.algebraMap_apply', HahnSeries.C_apply]

theorem smul_eq_algebraMap_mul (a : R) (y : R⸨X⸩) : a • y = algebraMap R R⸨X⸩ a * y := by
  rw [hahn_algebra_map_single_zero, HahnSeries.single_zero_mul_eq_smul]

theorem subalgebra_closed_under_smul_from_base (A : Subalgebra R R⸨X⸩) (a : R) {y : R⸨X⸩} (hy : y ∈ A) : a • y ∈ A := by
  rw [smul_eq_algebraMap_mul]
  exact A.mul_mem (A.algebraMap_mem a) hy

theorem alg_equiv_smul (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (a : R) (y : R⸨X⸩) : Φ (a • y) = a • Φ y := by
  rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul, map_mul, AlgEquiv.commutes]

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

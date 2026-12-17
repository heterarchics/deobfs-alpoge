module
public import Proofs.adelic_height_formula

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

private lemma smul_coeff_eq_algebraMap_mul {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    (m : transcendence_basis_data_gaussian_theta_transformations L K g) (c : L) (hc : c ≠ 0) :
    ((m.smul c hc).coeff : K) = algebraMap L K c * (m.coeff : K) := by
  show ((algebraMap L m.ring c * m.coeff : m.ring) : K) = _
  rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]

theorem instance_gaussian_theta_transformations_5 : smul_finite_val_scaling := by
  intro g L K _ _ _ _ m c hc L' K' _ _ _ _ _ _
  show algebraMap K K' ((m.smul c hc).coeff : K) • exteriorPower.ιMulti K' g
      (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K))) = _
  rw [smul_coeff_eq_algebraMap_mul, map_mul, ← IsScalarTower.algebraMap_apply, mul_smul]
  rfl

end bounded_height_framework_2.gaussian_theta_transformations

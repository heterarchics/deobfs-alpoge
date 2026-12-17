module
public import Proofs.patched_minor_determinant

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.char_zero_construction

open valuation_ring_division_transfer

public theorem derivation_part_identity_public : derivation_part_identity := by
  intro R K _ _ _ g F B _ _ _ _ π f i d left_kernel_of_one_minus_eps hd b
  let D' : Derivation ℤ B K := d.compAlgebraMap B
  have hD : ∀ x, D' x = d (algebraMap B K x) := fun _ => rfl
  have key := congrArg D'.liftKaehlerDifferential ((π.comm_ring_polynomial_derivative_structure f).expand b)
  simp only [map_smul, map_sum, Derivation.liftKaehlerDifferential_comp_D, hD,
    ← IsScalarTower.algebraMap_apply, hd, Algebra.smul_def] at key
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at key
  exact mul_left_cancel₀ left_kernel_of_one_minus_eps (key.trans (mul_comm _ _))

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.char_zero_construction

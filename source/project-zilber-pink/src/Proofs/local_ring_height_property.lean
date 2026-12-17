import Proofs.local_ring_membership
import Proofs.bounded_field_degree_2
import Proofs.factorial_unit_property
import Proofs.p_adic_frobenius_lift
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
open Matrix
theorem level_two_local_ring_property_valuation_matrix_and_height_bound : level_two_local_ring_property_p_adic_valuation_galois_2 := fun _ _ _ σ => by
  obtain ⟨c, c0, c1⟩ := σ.factorial_unit_implies_H_properties
  refine ⟨c, c0, fun Λ A _ _ ok g a h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  refine γ.lift δ (IsLocalRing.residue A) IsLocalRing.residue_surjective a.1.2 (mul_nonsing_inv _ (filtration_structure_filtration_weight_decomposition.bounded_det_F a))
    (fun i j b => by_contra fun z => b (a.2 i j z)) (fun i j b => by_contra fun z => b ((filtration_structure_filtration_weight_decomposition.action_inverse_id a).2 i j z)) ?_
  have : (IsLocalRing.residue A).mapMatrix (g - 1) = 0 := Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
  rw [map_sub, map_one, sub_eq_zero] at this
  rw [this]
  exact one_mem _
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant

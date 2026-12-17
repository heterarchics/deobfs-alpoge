import Proofs.p_adic_valuation_galois_2
import Proofs.matrix_weight_support
import Proofs.bruhat_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant
open Matrix

theorem local_ring_membership_result : local_ring_membership_condition_p_adic_valuation_galois_2 := fun _ _ _ σ => by
  obtain ⟨c, c0, c1⟩ := σ.parameterized_level_map
  refine ⟨c, c0, fun Λ A _ _ ok g a h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  refine γ.lift δ (IsLocalRing.residue A) IsLocalRing.residue_surjective a.1.2 (mul_nonsing_inv _ (filtration_structure_filtration_weight_decomposition.bounded_det_F a))
    (fun i j b => by_contra fun z => b (a.2 i j z)) (fun i j b => by_contra fun z => b ((filtration_structure_filtration_weight_decomposition.action_inverse_id a).2 i j z)) ?_
  have : (IsLocalRing.residue A).mapMatrix (g - 1) = 0 := Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
  rw [map_sub, map_one, sub_eq_zero] at this
  rw [this]
  exact one_mem _

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.differentiability_determinant

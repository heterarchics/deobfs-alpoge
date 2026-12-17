import Proofs.local_ring_lift
import Proofs.bounded_field_degree_2
import Proofs.factorial_unit_property
import Proofs.lifting_approximation_properties
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
open differential_order (spanning_communicator_condition integer_vector_equiv graded_hopf_algebra_structure PerfectoidData)
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : lie_algebra_basis_structure l}
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
theorem submonoid_characterization_from_global_hypotheses (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) : pade_approximation_main.submonoid_characterization := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.factorial_unit_implies_H_properties
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((local_lift_construction leaf_2 e).bounded_factorial_instance (by omega))
  exact submonoid_equality_criterion_algebraic_group_decomposition (local_lift_construction leaf_2 e) (by omega) γ δ
end almost_complex_lattice_automorphic.algebraic_group_decomposition

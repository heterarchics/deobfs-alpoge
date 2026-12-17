import Proofs.adic_lift_power_series
import Proofs.bounded_field_degree_2
import Proofs.iterative_approximation
import Proofs.adic_completeness
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition PowerSeries
namespace domain_conditions
variable {n l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A : Type} [CommRing A] {Z : vec_2 n A}
end domain_conditions
theorem holds_field_extension_approximation (leaf_2 : loc_global_hypotheses) : base_case_power_series_existence := fun s => by
  obtain ⟨c, c0, g⟩ := adic_completeness_from_prime_bound s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨two_pow_le_ack_three, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact domain_conditions.p_adic_lift_with_torsion_free_base e.toapprox_condition_A e.v.hp.1 two_pow_le_ack_three (leaf_2.2 p e).2.2.1 g
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining

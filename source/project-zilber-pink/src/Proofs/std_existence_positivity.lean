import Proofs.mask_matrix_weight_lattice
import Proofs.bounded_field_degree_2
import Proofs.height_jacobson_lift
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open algebraic_group_decomposition (G approx_condition_A unit_separated_ring)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : sq_matrix n A}
variable {φ : A →+* A} {u : sq_matrix n A}
theorem std_existence_with_positivity (h : algebraic_group_decomposition.integral_lattice_basis_property) (h' : algebraic_group_decomposition.frobenius_twist_property) (σ : algebraic_group_decomposition.Std H) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H))) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 3) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ minimal_idempotent_structure H c ∧ morphism_data_spectral_diophantine_framework H c := by
  obtain ⟨c, c0, κ⟩ := height_bound_composition h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := local_ring_adic_complete F; have := residue_field_of_alg_closed_is_alg_closed_congruence_adic_lifting F
  obtain ⟨h, b, e⟩ := a Λ F (frobenius_ring_hom hp z) p 1 hp.two_le (integral_at_top (factorial_le_tower_exp (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (one_weight_support_and_adic_conditions (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
end almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting

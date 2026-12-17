import Proofs.weight_gap_divisibility
import Proofs.bounded_field_degree_2
import Proofs.witt_vector_lift_compat
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open almost_complex_lattice_automorphic.weight_decomposition_data (padic_data_structure lift_condition_for_members lift_ideal_map flat_mul_right lift_ring_homomorphism_compat span_t_le_R_one prime_span_self_condition derivative_transition_matrix frame_structure_pade_approximation_main eq_zero_of_mem_all_powers)
open frobenius_lift_framework (graded_structure)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ Λ' : algebraic_group_decomposition.lie_algebra_basis_structure l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : sq_matrix n A}
  {Z Z' : vec_2 n A}
variable {s : ℤ} {c : A} {u : sq_matrix n A} {ν : Fin l → ℤ}
theorem opaque_factorization_approximation_result : factorization_and_approximation_property := almost_complex_lattice_automorphic.pade_approximation_main.uniform_property_def_pade_approximation_main.up ( induction_on_Q fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w p_lifts_to_ring _ I _ _ _ _ _ P h_conj_witness_2 f =>
  ⟨K.factorization_existence_witt_vector_factorization I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.lift_and_factorization I.ok.1 P I.ok.2.2 f q w.2.1 (teichmuller_unique_hausdorff (mem_span_singleton_self _) (exists_pth_power_mod_p w) (lift_ring_homomorphism_compat h_conj_witness_2 p_lifts_to_ring)) h).2⟩)
end almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation

import Proofs.witt_vector_lift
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
variable {U V : presentation_data_pade_approximation_main p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
namespace hensel_lift_structure
variable (K : hensel_lift_structure p H μ) (ok : a.base_change_data p H μ ⊤)
include K ok
variable (el : formal_etale_algebraic_uniqueness) (twisted_eval_hom : p_henselian_dual_basis) (w : growth_condition_siegel_parabolic_covering p W) (p_lifts_to_ring : Lift p σ)
include el twisted_eval_hom w p_lifts_to_ring
end hensel_lift_structure
theorem opaque_lifts_existence_uniqueness (el : formal_etale_algebraic_uniqueness) (twisted_eval_hom : p_henselian_dual_basis) : existence_and_uniqueness_of_lifts := almost_complex_lattice_automorphic.pade_approximation_main.uniform_property_def_pade_approximation_main.up ( induction_on_Q fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w p_lifts_to_ring => by
  subst e
  exact ⟨K.existence_of_lift_from_unit ok el twisted_eval_hom w p_lifts_to_ring, fun _ I => ⟨K.lift_compatibility_with_morphism el twisted_eval_hom w p_lifts_to_ring I, fun _ _ _ z _ => K.dual_pair_sum_mul_invariance ok I z⟩⟩)
end almost_complex_lattice_automorphic.pade_approximation_main.matrix_determinant_diophantine_approximation

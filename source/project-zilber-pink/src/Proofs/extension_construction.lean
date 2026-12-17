import Proofs.galois_subgroup_conditions
import Proofs.charpoly_pairing_properties

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining
variable (S : zeta_measure_structure)
def ext_property_def : Prop := Ext S → eigenspace_decomposition_condition → p_adic_log_spectrum_bound → pairing_condition_property → dichotomy_subspace_or_pair S → p_adic_membership_claim S
theorem ext_main_construction (x : Ext S) (ty : eigenspace_decomposition_condition) (coefficient_true_branch : real_field_extension_bound S) (is : def_conjecture_hypothesis_coercions_4 S) (rk : p_adic_membership_claim S) (co : reduction_and_galois_descent) (en : prop_step_bound_20_to_40 S) (pa : complex_vanishing_from_base S) (re : prop_field_property_one S)
    (a : valuation_integrality_spectral.ext_implies_uniform_bounded_prime_existence S) (b : valuation_integrality_spectral.ext_implies_p_adic_membership_gives_bounded_conductor S) (c : valuation_integrality_spectral.prop_d_via_conjunction_transfer S) (d : valuation_integrality_spectral.hypothesis_implies_d S) (e : valuation_integrality_spectral.hypothesis_implies_e S) (f : valuation_integrality_spectral.hypothesis_implies_f S) (g : valuation_integrality_spectral.hypothesis_implies_g S)
    (h : valuation_integrality_spectral.bounded_communicator_or_core_implication S) (i : valuation_integrality_spectral.hypothesis_chain_implies_final S) : E.definition_coefficient_bounds_4 S :=
  have j := valuation_integrality_spectral.min_add_x S a b c d e f g h i x rk ty
  re x ty coefficient_true_branch j.1 (pa is j.2 co en)
end almost_complex_lattice_automorphic.lie_adjugation_intertwining

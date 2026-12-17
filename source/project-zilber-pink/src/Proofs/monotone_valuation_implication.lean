import Proofs.valuation_ring_lift
import Proofs.valuation_lifting_scheme
import Proofs.lie_adjugation_padic_approx

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius

def opaque_monotone_property_definition : Prop := minimal_model_quantifier fun _ m V _ => ∀ A A', OpSubgroupStructure m A' → m.frame_structure_pade_approximation_main V A' → A' ≤ A → A ≤ m.Γ → m.frame_structure_pade_approximation_main V A
def opaque_main_implication_chain_valuation_frobenius_approximation : Prop := measurable_bounded_measurable_bounded_integrability.universal_equivalence_and_implication_subgroup_valuation_equivalence → good_point_characterization_derivations_valuations_frobenius → opaque_monotone_property_definition → prime_lifting_property → m_def_5 → valuation_and_prime → basis_diagonalization → p_adic_multiplicativity_property_valuation_frobenius_approximation → m_def_3 → auxiliary_predicate_property → coprime_valuation_property → parametrized_property → hensel_lifting_etale → refinement_existence →
  ∀ S, matrix_degree_bounded.is_valid_section S → valuation_lifting.strong_frobenius_property S
def opaque_secondary_implication : Prop := matrix_degree_bounded.prime_field_extension → divisibility_and_coprime_property → ∀ S, matrix_degree_bounded.is_valid_section S → lie_adjugation_intertwining.existence_of_c_n S

end almost_complex_lattice_automorphic.valuation_frobenius_approximation

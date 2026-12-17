import Proofs.torus_period_domain_axioms
import Proofs.siegel_theta_reduction
import Proofs.sparse_generator_bound
import Proofs.block_diagonalization_bound
import Proofs.implies_main_result
import Proofs.analytic_bound_base_case
import Proofs.lie_subalgebra_bounds_2
import Proofs.opaque_main_result
import Proofs.hermite_theta_moment
import Proofs.moderate_growth_theta

set_option autoImplicit false
namespace approximation_growth_bounds.J
open matrix_quadratic_form_bounds axiom_bundle_derivations

theorem frame_structure_instance : gaussian_sum_period_domain.Frame :=
  ⟨axiom_bundle_derives_period_domain_axiom ⟨⟩, derive_symplectic_action_axiom ⟨⟩, prop_5_2 ⟨⟩, prop_6_2 ⟨⟩, prop_7_2 ⟨⟩, prop_8_axiom_bundle_derivations ⟨⟩, prop_9_2 ⟨⟩, prop_10_axiom_bundle_derivations ⟨⟩, prop_11_axiom_bundle_derivations ⟨⟩, prop_12_axiom_bundle_derivations ⟨⟩,
    prop_13_axiom_bundle_derivations ⟨⟩, prop_14_axiom_bundle_derivations ⟨⟩, prop_15_axiom_bundle_derivations ⟨⟩, prop_16_axiom_bundle_derivations ⟨⟩, root_counting_bound_from_axiom_bundle ⟨⟩, span_surjectivity_from_axiom_bundle_axiom_bundle_derivations ⟨⟩, central_element_conjugation_invariance_from_axiom_bundle ⟨⟩, bounded_lie_approximation_from_axiom_bundle ⟨⟩, axiom_bundle_derives_base_exists_for_all_c ⟨⟩,
    axiom_bundle_derives_torus_shift_covering ⟨⟩, derive_field_automorphism_compatibility ⟨⟩, automorphism_inverse_symplectic_from_axiom_bundle ⟨⟩, analytic_closure_implies_automorphism_transitivity ⟨⟩, prop_24 ⟨⟩⟩

theorem opaque_property_instance_via_bound : transcendence_approximation_main.existence_of_bound_fast_growing_bounds_algebraic_2 :=
  have h := zero_count_main.transcendental_integrability.recursive_finset
  have l := transcendence_approximation_main.transcendental_integrability.recursive_finset
  l.finsupp_of_tuple h.alg (l.ring_hom_agreement_on_vanishing_elements h.alg h.reg) (l.low h.alg
    (h.hyp h.alg (h.norm_bound_via_real_span h.alg (h.step h.alg h.exit h.lan)) h.det h.reg) (l.fork l.rel l.lift))

end approximation_growth_bounds.J

import Proofs.laurent_pole_approximation
import Proofs.vanishing_order_bump_functions
import Proofs.jacobian_chart_compatibility

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

theorem main_hypothesis_bundle_construction (s : discriminant_fiber_algebra.valuation_subring_axioms) (l : entropy_admissibility) (e : discriminant_fiber_algebra.core_hypotheses_bundle) (b : fiber_count_bound_height_bound_conjectures_3) (c : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound)
    (v : Core.core_hypotheses_bundle) (a : admissible_axioms) : core_hypotheses_bundle := by
  have distance_p1X_2L := s.subalgebra_genus_properties_2 s.lattice_reduction_axioms
  have discr := s.monic_discriminant distance_p1X_2L s.disc_and_sep
  have lattice := s.lattice s.lattice_reduction_axioms
  have leading := s.leading s.disc_and_sep discr
  have family := s.family s.lattice_reduction_axioms
  have section_space_on_open := s.section_space_on_open l s.disc_and_sep
  exact ⟨s.lattice_reduction_axioms, distance_p1X_2L, s.disc_and_sep, discr, lattice, s.resultant_chain_conclusion s.lattice_reduction_axioms distance_p1X_2L s.disc_and_sep discr lattice leading,
    family, s.uniform_discriminant s.lattice_reduction_axioms distance_p1X_2L s.disc_and_sep discr
      (s.disc_universal_over_ring s.lattice_reduction_axioms distance_p1X_2L s.disc_and_sep discr lattice leading) family, section_space_on_open,
    s.conn_near_roots l e b s.disc_and_sep discr section_space_on_open, c.height_with_iff.jacobian_groupoid_props, c.height_with_iff.root, c.height_with_iff.ring_span_char,
    c.normalForm, c.automorphism_ext_field, e.basis_existence, v.cond_implication, v.h_weight_limit, v.dual, a⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

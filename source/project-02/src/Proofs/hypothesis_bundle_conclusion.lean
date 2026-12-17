import Proofs.fiberwise_factorization_shift
import Proofs.bounded_growth_main_bundle

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system

theorem analytic_shift_and_subalgebra.main_hypothesis_bundle_construction (s : discriminant_fiber_algebra.valuation_subring_axioms) (e : diophantine_approximation_main_3.core_hypotheses_bundle) (b : integral_covering_and_lifting.integrally_closed_curve_properties) (p : embedding_structure_sieve_bilinear_intersection_axioms) : analytic_shift_and_subalgebra.core_hypotheses_bundle :=
  ⟨e.lattice_reduction_axioms, e.subalgebra_genus_properties_2, e.disc_and_sep, e.monic_discriminant,
    s.disc_universal_over_ring e.lattice_reduction_axioms e.subalgebra_genus_properties_2 e.disc_and_sep e.monic_discriminant e.lattice (s.leading e.disc_and_sep e.monic_discriminant),
    e.uniform_discriminant, s.graded_unit_scaling_alg_hom, e.conn_near_roots, s.conclusion_f_2 e.subalgebra_genus_properties_2 e.monic_discriminant e.conn_near_roots, s.avoid,
    s.conclusion_g_2 e.lattice_reduction_axioms e.subalgebra_genus_properties_2 e.disc_and_sep s.avoid s.degenerate,
    s.derivation_existence_weierstrass e.lattice_reduction_axioms e.subalgebra_genus_properties_2 e.monic_discriminant e.conn_near_roots s.high_power_in_subalgebra
      (s.frames e.lattice_reduction_axioms e.subalgebra_genus_properties_2 e.disc_and_sep e.monic_discriminant e.resultant_chain_conclusion e.family), b, p⟩

theorem has_nat_size.main_hypothesis_bundle_construction (s : diophantine_approximation_main_3.valuation_subring_axioms) (l : entropy_admissibility) (x : structure_embedding) (e : diophantine_approximation_main_3.core_hypotheses_bundle) (b : integral_covering_and_lifting.integrally_closed_curve_properties)
    (p : embedding_structure_sieve_bilinear_intersection_axioms) : has_nat_size.core_hypotheses_bundle := by
  have form := s.cone_bound_implication_2 e
  have dual := s.dual_height_monotonicity_statement e (s.corollary_statement_2 e)
  have finite := s.hahn_series_implication l e dual (s.function_growth_bounds e)
  exact ⟨e, form, s.main_implication_13 l e form dual finite (s.galois_point_extension l e), s.determinant_lower_bound l e form dual, s.h_main_bound_6 e form,
    s.weighted_det_integrability l (s.slice_extension_impl l x) (s.box_twist_implication l) (s.box_twist_det_nonvanish l (s.tensor l)), s.positive l,
    s.existence_of_etale_quotient_with_derivations l e form dual (s.box_twist_implication l) (s.def_basis_construction l e form finite) (s.box_twist_implies_separable l), b, p⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system

import Proofs.sc_lower_bound_ackermann
import Proofs.self_referential_existence
import Proofs.diophantine_approx_bound_4
import Proofs.bounded_degree_existence

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.J
open almost_complex_lattice_automorphic
variable {F : Sc} {S : zeta_measure_structure}
def all_subsets_satisfy_property : Prop := ∀ (S : zeta_measure_structure) D, H.commutativity_under_transfer (S.C D)
theorem weight_function_sieve_bilinear_intersection_axioms {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ} (s : bounded_integral_element_bounded_integrality D R) : gl_scaling_invariance.spectral_gap_data D R := ⟨s.2.1.1, fun i j k => by have := s.2.1.2 i j k; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
theorem opaque_X_property_from_group_data (g : fast_growing_structure F) (n : uniform_filtration_lift_structure F S) (a : diophantine_approximation_and_covering.prop_holds_diophantine_approximation_and_covering_5 F) (b : diophantine_approximation_and_covering.image_density_property F) (c : diophantine_approximation_and_covering.analytic_equivalence_bound_instance F) (d : diophantine_approximation_and_covering.trivial_function_construction F S) (e : approximation_valuation_bounds.prop_canonical_bound F S) (f : fast_growing_bounds_algebraic.bounded_N_property F S)
    (z : Z.height_growth_for_collection F S) (m : X.condition_one_x F S) : X.condition_two (iterate_99 F) S := fun D R s => by
  have t := iterate_preserves_domain g s 97
  rw [unfold_97]
  generalize F^[97] R = Q at t
  have u := sd_bounded_by_dim t (infl_le_one_step g Q)
  have v := sd_bounded_by_dim u (infl_le_one_step g _)
  exact ⟨⟨v.1, weight_function_sieve_bilinear_intersection_axioms v, (a D _ _ u le_rfl).2.1, fun y h => ((b D _ _ u le_rfl).1 y h).2.2, _, le_rfl, c D _ _ u le_rfl⟩,
    (Nat.add_le_add_right (n.nm D 3 Q t (compatible_structure_from_base t.1)).r 2).trans (sc_growth_lower_bound g _), e D _ u, ⟨_, le_rfl, d D _ _ u le_rfl⟩, ⟨_, le_rfl, f D _ u⟩,
    ⟨_, le_rfl, z D _ u⟩, m D _ u⟩
theorem ht (h : H.large_radius_conclusion) (g : fast_growing_structure F) (i : X.condition_two F S) : fast_growing_bounds_algebraic.number_theoretic_transfer (iterate_99 F) S := fun D R s => almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure.prime_ideal_height_lift (h S D _ (i D R s)) (ack_bound_ackermann_iterate_bounds_2 g)
end fast_growing_bounds_algebraic.J

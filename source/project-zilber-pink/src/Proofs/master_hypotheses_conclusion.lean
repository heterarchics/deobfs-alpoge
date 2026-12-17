import Proofs.iterate_bound_extraction
import Proofs.fast_growing_bounds
import Proofs.diophantine_approx_bound_4

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction
open almost_complex_lattice_automorphic

theorem exit (kf : K.bounded_set_finiteness) (approx_norm : gl_scaling_invariance.bounded_B_for_all_eps) (sg : def_finite_stratification) {F : ℕ → ℕ} {S : zeta_measure_structure} (f : pair_nb_condition S) (g : fast_growing_structure F) (lc : equivariant_pair_congruence.bounded_degree_bound_property_equivariant_pair_congruence F) (i : X.X_definition F S)
    (e : X.power_of_p_decomposition F S) : approximation_valuation_bounds.prop_universe_bound (iterate_99 F) S := fun D U₀ R h => by
  have i := i D U₀ R h
  obtain ⟨-, _, _, ⟨s, -⟩, -⟩ := h
  exact (iterate_ninety_eight_property kf approx_norm sg f g lc D U₀ _ (le_trans (gl_scaling_invariance.tower_one_lower_bound s.1) (g.le R)) i (e D R s)).imp fun _ p =>
    ⟨p.1.trans_eq (Function.iterate_succ_apply F 98 R).symm, p.2⟩
end fast_growing_bounds_algebraic.master_hypotheses_and_witness_extraction

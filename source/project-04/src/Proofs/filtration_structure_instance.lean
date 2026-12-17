import Proofs.bounded_degree_implications
import Proofs.interpolation_degree_bounds
import Proofs.transcendence_basis_construction
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_main_conjectures.transcendence_basis_construction.Y
open effective_complexity_bounds transcendence_main_conjectures.W
theorem mapped_generator (index_map_fin2_to_fin7 : transcendence_main_conjectures.Y.automorphic_forms) (binomial_poly_def : effective_complexity_bounds.ranking_property) (h_effective_transcendence : effective_complexity_bounds.effective_transcendence_bounds) (ids : effective_complexity_bounds.effective_algebraic_independence) (descend_2 : derivation_approximation_framework.height_property_simplified_transfer) : transcendence_main_conjectures.Y.filtration_structure_module_map_teichmuller_2 := by
  obtain ⟨C, hC, index_map_fin2_to_fin7⟩ := index_map_fin2_to_fin7
  refine ⟨fun g => U 4 (C (U 40 (g + g)) + U 40 (g + g)), fun g => ?_, fun g K σ _ _ _ w s gt nb => ?_⟩
  · have a := bounded_by_m.ack_le_add_iter (k := 19) (transcendence_main_conjectures.valuation_approximation_interpolation.W.U_bound_by 40 (g + g)) (.add (j := 0) (x := g) .le_of_le_R .le_of_le_R)
    exact (bounded_by_m.ack_le_add_iter (transcendence_main_conjectures.valuation_approximation_interpolation.W.U_bound_by 4 _) (.add (.ack_le_add_iter (hC _) a) (a.mono (Nat.le_add_left _ _)))).mono
  · have l : g ≤ U 40 (g + g) := le_self_add.trans (U_lower_bound _ _)
    have l1 : U 1 g ≤ U 40 (g + g) := U_monotone
    let e := (Fintype.equivFin σ).symm
    obtain ⟨E, _, _, n, x, T, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, i, h⟩ := make_instance ids descend_2 s gt nb e
    obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := one_2 binomial_poly_def h_effective_transcendence (f := e ∘ T) (g := C (U 40 (g + g)) + U 40 (g + g)) i (s.1.trans (l.trans le_add_self))
    refine ⟨P, p1, p2, fun y m le => two_pow_le_ack_three y ?_⟩
    obtain ⟨F, _, _, φ, f1, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and⟩ := reduction_map_nonvanishing_coefficient g
    choose y' hy using fun i => parametric_hypotheses_imply_cardinality_bound _ (m (e i))
    refine (index_map_fin2_to_fin7 _ E _ (s.1.trans l) _ x T a1 a2 a3 a_le_t_minus_invR_times_J_with_Q F y' (f1.trans l1) (f2.trans l1) (h y le F φ y' (funext hy))).imp (fun a => ?_) fun a => ?_
    · have := bounded_ackermann_dependence_framework.ex_pow_two_monotone (le_self_add (b := U 40 (g + g))) (bounded_ackermann_dependence_framework.polynomial_data_structure.preserved_under_ring_hom_algebraic_dependence_degree_transfer φ a)
      rwa [show φ ∘ y' ∘ T = y ∘ e ∘ T from funext fun i => hy (T i)] at this
    · have := pair_four_eq_and (y' (T 0)) (C (U 40 (g + g)) + U 40 (g + g)) (l.trans le_add_self) ((a _).trans (Nat.cast_le.2 le_self_add))
      rwa [hy] at this
end transcendence_main_conjectures.transcendence_basis_construction.Y

import Proofs.valuation_submodule_constructions
import Proofs.valuation_subring_divisibility
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.jacobian_transcendence.C

theorem if_then_pick (monomial_weight : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) (tag_of : derivation_approximation_framework.uniform_bounded_property) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (main_conclusion_dvr_valuation_derivations : transcendence_main_conjectures.C.valuation_covering_property) (main_result_26 : transcendence_main_conjectures.C.transcendence_finiteness_property) : transcendence_main_conjectures.C.transcendental_element_valuation_property := by
  intro k K _ _ _ _ fg σ _ _ z D f ι _ b μ w l e T pull_preserves_finite_type hb ⟨le_E_j, y, g, tb, degree_bound_s, hg⟩ ⟨j, tr⟩ hT
  have rr := (C_implies_main_result k K fg σ z D f).1 μ
  obtain ⟨N, x, 𝒢, pd, fin, pu⟩ := main_conclusion_dvr_valuation_derivations k K fg σ z D f ι b μ w pull_preserves_finite_type hb
  obtain ⟨O, u, i, A, m, t, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := combined_construction f monomial_weight height_function_diameter_properties_from_analyticity (b j) tr (fun O n => by_contra fun c => n (by
      have := hb O
      rwa [if_neg fun h => c (h j)] at this)) e T hT _ pull_preserves_finite_type.choose_spec (fun Φ => sigma_tendsto_at_top f differential_ideal_condition_holds_algebraic_independence_transfer_4 tag_of le_E_j tb degree_bound_s fun a s => ((rr l).1 _).1 (hg a s))
    𝒢 (fun O s => let ⟨_, _, _, u, i, v, _⟩ := pd O s; ⟨u, i, v⟩) fin (transcendence_main_conjectures.C.C_valuation_submodule_constructions_2 D μ) (fun m => (rr m).2.1 pull_preserves_finite_type) (fun m g => ((rr m).1 g).1) pu (transcendence_main_conjectures.C.sc_reaches_class k)
    fun O u i T v p s => ((main_result_26 k K fg σ).1 O u i T v p s).imp fun _ q => ⟨q.1, q.2, q.2.2.2.2.1⟩
  exact ⟨O, u, i, A, m, t, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six _, a7⟩
end transcendence_main_conjectures.jacobian_transcendence.C

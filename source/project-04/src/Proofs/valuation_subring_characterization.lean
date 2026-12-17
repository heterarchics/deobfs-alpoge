import Proofs.valuation_submodule_constructions
import Proofs.log_derivative_valuation
set_option autoImplicit false

namespace transcendence_main_conjectures.derivation_valuation_discriminant.C
theorem reduction_map_adjoin_preserved (transcendence_linear_dependence_from_unique_derivation : transcendence_main_conjectures.C.transcendence_linear_dependence_condition_valuation_submodule_constructions) (valuation_characterization_via_subrings_gauss_valuation_construction_2 : transcendence_main_conjectures.C.valuation_characterization_via_subrings_valuation_submodule_constructions) (derivation_valuation_transfer_from_hypotheses : transcendence_main_conjectures.C.derivation_valuation_transfer_valuation_submodule_constructions) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (monomial_weight : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : transcendence_main_conjectures.C.height_multiplicative_transcendence_main_conjectures := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E teichmuller_rep_eval main_conclusion_quotients_generate_valuation_conditions lift_to_zmod_p_pow μ c m0 al
  obtain ⟨𝒱, I, good_subring_from_det_bound, un, hU⟩ := valuation_characterization_via_subrings_gauss_valuation_construction_2 k K M σ z D y E teichmuller_rep_eval main_conclusion_quotients_generate_valuation_conditions lift_to_zmod_p_pow μ
  have rr := (C_implies_main_result k K teichmuller_rep_eval.fg σ z D teichmuller_rep_eval).1 μ
  have := (good_subring_from_det_bound I (.inl rfl)).1.1
  obtain ⟨m, l, p, q, r⟩ := combined_construction (R := transcendence_main_conjectures.C.C_valuation_submodule_constructions_2 D μ) teichmuller_rep_eval lift_to_zmod_p_pow lifted_char_poly_eval monomial_weight (fun O h => (good_subring_from_det_bound O (.inr h)).2)
    (fun a g => ⟨fun h => ((hU a _).1 (Submodule.subset_span ⟨a, le_rfl, g, h, rfl⟩)).1, fun h => (eventually_valuation_power_lt_one un _).elim fun n w => color_indicator (y_property_transfer teichmuller_rep_eval lift_to_zmod_p_pow) ((hU n _).2 ⟨h, w⟩)⟩)
    (fun w h g a => (derivation_valuation_transfer_from_hypotheses k K M σ z D y E teichmuller_rep_eval main_conclusion_quotients_generate_valuation_conditions lift_to_zmod_p_pow w h).1 g ((rr w).2.2.1 m0 g a)) (transcendence_linear_dependence_from_unique_derivation k M lift_to_zmod_p_pow.fg _) al
  exact ⟨m, l, (rr m).2.2.2 p q r⟩
end transcendence_main_conjectures.derivation_valuation_discriminant.C

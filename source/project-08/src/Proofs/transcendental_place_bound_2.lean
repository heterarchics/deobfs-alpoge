module
public import Proofs.valuation_transcendence_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main

theorem field_extension_transcendental_bound_implication : main_implication_transcendental := by
  intro intro_3 h_param_7 F K _ _ _ hK t ht Z
  have h_cone_admissibility : valuation_height_bounds_4.heights_valuations_kahler.upper_range_set F K = approximation_valuation_subrings_valuation_transcendence_main F K := rfl
  rw [h_cone_admissibility]
  exact h_param_7 F K (intro_3 F K hK) t _ ht le_rfl Z

end bounded_height_framework.valuation_transcendence_main

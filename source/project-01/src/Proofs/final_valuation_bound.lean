import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators

theorem final_valuation_bound_conclusion : final_valuation_conclusion := by
  intro s r D W T θ e t g φ _ _ P 𝓛 hF hu hs pred_trace hra hl hi multi_index_state_construction hcol cl_plus_aj_bound
  refine ⟨fun j f i => ?_, fun o f => ?_⟩
  · rcases i with ((((_ | l) | l) | ⟨_ | l, i⟩) | _ | q)
    · exact hF _ _ (hu _)
    · exact hF _ _ (hl f l)
    · exact hF _ _ (hi f l)
    · exact hF _ _ (hra j f i)
    · exact hF _ _ (hcol j f l i)
    · exact hF _ _ (hs _)
    · exact hF _ _ (pred_trace j f q)
  · rcases o with _ | j
    · exact hF _ _ (multi_index_state_construction f)
    · exact hF _ _ (cl_plus_aj_bound j f)

end bounded_height_framework_2.witt_vector_valuation_filtration

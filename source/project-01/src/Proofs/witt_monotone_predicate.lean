import Proofs.witt_vector_filtration_3

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices

theorem monotone_in_k_prop_witt_vector_valuation_filtration_3_3 : monotone_in_k_prop_witt_vector_valuation_filtration_3_2 := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, group_convolution_form⟩ := hQ
  refine ⟨R, mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hR a ha).trans (by exact_mod_cast hk), group_convolution_form⟩

end bounded_height_framework_2.witt_vector_valuation_filtration

module
public import Proofs.derivation_extension_schinzel

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
open bounded_height_framework.V.four_distinct_indices
open Fintype (card)

theorem opaque_main_composite_theorem (eventually_near_zero_2 : derivation_evaluation_formulas) (hroots : monic_divisibility_transfer_schinzel_height_bounds_2) (h_deformation : main_implication_chain_finitely_generated_field)
    (htan : main_implication_chain_2_schinzel_height_bounds) (hint : main_implication_chain_3_schinzel_height_bounds) : goal_from_growth_number_field_approximation_and_witt_vectors_3 := by
  intro place pm_map_sigma_mul_G_identity ext a G G' reduce_polynomial_identity_to_S total_coeff_degree γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ e c t ϑ hcard hsize hvalid hreg hind
  obtain ⟨κ, hc, D, hfg, exists_integer_valued_element_sharing_kernel⟩ := h_deformation pm_map_sigma_mul_G_identity eventually_near_zero_2 γ σ Ω s r 𝒮 c t ϑ hreg hind
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  choose q hq using fun b => hint place pm_map_sigma_mul_G_identity ext eventually_near_zero_2 hroots a G G' reduce_polynomial_identity_to_S total_coeff_degree γ σ Ω s r g 𝒮 ρ c κ hc (D b) hfg
    hs hcard hsize
  refine ⟨fun b k => (D b ⟨c k, hc k⟩ : Ω), q, t, ϑ, fun b I l k => (hq b).1 I l k, hreg, exists_integer_valued_element_sharing_kernel, ?_⟩
  intro S' _ _ t' threshold_val _ h_level_bounds b
  exact ⟨htan pm_map_sigma_mul_G_identity ext eventually_near_zero_2 hroots γ σ Ω s r 𝒮 ρ e c κ hc (D b) hfg hvalid S' t' threshold_val h_level_bounds,
    fun I y hI boolean_component_weight l => (hq b).2 S' t' threshold_val h_level_bounds I y hI boolean_component_weight l⟩

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive

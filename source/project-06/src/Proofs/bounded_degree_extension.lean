import Proofs.number_field_height_bound_3

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.number_field_height_bound
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

theorem trivial_implication_2_number_field_height_bound : bounded_degree_extension_prop := by
  intro hS F γ σ ι κ _ _ _ _ _ _ _ s r n M 𝒮 ρ c Y hι hY hW h_solution_exists
  obtain ⟨E, _, _, _, y, total_coeff_degree, h_approx_bound_12, hy⟩ := hS γ ι κ F M M Y c hι hY h_solution_exists
  obtain ⟨z, q, t₀, h_total_degree_bound_4, hw, hz, hq⟩ := hW E (algebraMap F E ∘ c) y hy
  classical
  refine ⟨E, inferInstance, inferInstance, inferInstance, Finset.univ.image y, z, q, t₀, h_total_degree_bound_4, hw, total_coeff_degree,
    Finset.card_image_le.trans (by simpa using hι), ?_, ?_, ?_⟩
  · simpa using h_approx_bound_12
  · intro b k
    obtain ⟨l, hl⟩ := hz b k
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, hl⟩
  · intro b I l k α
    simpa using hq b I l k α

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.number_field_height_bound

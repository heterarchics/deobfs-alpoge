module
public import Proofs.germ_approximation_existence

namespace bounded_height_framework.V.height_bound_roth_theorem

public theorem germ_final_assembly_height_bound_roth_theorem_3 : germ_final_assembly_height_bound_roth_theorem_2 := by
  intro hS morphism_evaluation_at_points hP F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result_2 hd_one_one h12
  have hs : 𝒢.germ_hypothesis_bundle a a' X L r ξ y I v u := ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result_2, hd_one_one, h12⟩
  obtain ⟨N, τ, hb, hu, hl, h_t_mem_invariant⟩ := hS F 𝒢 a a' X L r ι γ β ξ y I v u hs
  refine ⟨N, τ, hb, hu, hl, fun w C => ?_⟩
  have hz := morphism_evaluation_at_points F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl h_t_mem_invariant w C
  have hp := hP F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl h_t_mem_invariant w C
  exact ⟨hz.1, fun q hq hn hw hwq => ⟨hz.2 q hq hn hw hwq, hp q hq hn hw hwq⟩⟩

end bounded_height_framework.V.height_bound_roth_theorem

import Proofs.derivation_filtration

set_option autoImplicit false
namespace derivation_approximation_framework.nonvanishing_rank_stop
theorem pointwise_complex_relation_lift_instance : derivation_approximation_framework.pointwise_complex_relation_lift := by
  intro word_map_in_power block_to_move_alt k _ _ _ N δ d
  choose μ hμ using word_map_in_power k N
  obtain ⟨B, hB⟩ := block_to_move_alt μ k N δ d
  refine ⟨B, fun t ht K hK X hX => ?_⟩
  obtain ⟨𝒵, a, b, c⟩ := hB t ht K hK X hX
  refine ⟨𝒵, a, b, fun Z morphism_evaluation_at_points => ?_⟩
  obtain ⟨i, e, l, curry_pair, n⟩ := c Z morphism_evaluation_at_points
  exact ⟨i, curry_pair.imp fun T h => ⟨fun A m => (h.1 A m).trans l, h.2⟩, fun e' h => n (hμ e Z curry_pair e' h)⟩
end derivation_approximation_framework.nonvanishing_rank_stop

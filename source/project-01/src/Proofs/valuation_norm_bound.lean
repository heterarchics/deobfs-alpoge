module
public import Proofs.valuation_wronskian_properties
public import Proofs.stalk_definedness_generic_point
public import Proofs.finite_place_norm_bound

@[expose] public section

namespace bounded_height_framework_2.distance_completeness
open smooth_proper_scheme_over_field

theorem implication_single_a_valuation_wronskian_derivation_main_3 : finite_place_norm_bound := by
  intro hL k _ _ V ι t f hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact fun N => ⟨N, fun F _ _ _ P w hreg hb => ⟨hreg j, hb j⟩⟩
  | algebraMap c =>
    intro N
    obtain ⟨N', hN'⟩ := finite_place_norm_bound.norm_bound_in_extensions k c
    exact ⟨N', fun F _ _ _ P w _ _ => ⟨base_field_defined_at_point _ c, P.evaluation_on_constants c ▸ hN' F w⟩⟩
  | add x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨2 * (N₁ * N₂), fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨-, -, -, -, height_sum_bound_root_of_unity_height⟩ := (hL F).1 w (P.pullback_section_to_ring x) (P.pullback_section_to_ring y)
    obtain ⟨h2, h_bound_121, -, -⟩ := (hL F).2.1 w 2 (N₁ * N₂)
    obtain ⟨h_first_component, h_32, -, -⟩ := (hL F).2.1 w N₁ N₂
    have h_lower_bound_18 := ((hL F).2.1 w N₂ 1).1
    refine ⟨(germ_image_set P.pt).add_mem r₁ r₂, ?_⟩
    rw [P.evaluation_additive_quadratic_form_evaluation_properties r₁ r₂, h_bound_121, h_32]
    refine height_sum_bound_root_of_unity_height.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h2))
    exact max_le (b₁.trans (le_mul_of_one_le_right (zero_le_one.trans h_first_component) h_lower_bound_18))
      (b₂.trans (le_mul_of_one_le_left (zero_le_one.trans h_lower_bound_18) h_first_component))
  | mul x y _ _ hx hy =>
    intro N
    obtain ⟨N₁, h₁⟩ := hx N
    obtain ⟨N₂, h₂⟩ := hy N
    refine ⟨N₁ * N₂, fun F _ _ _ P w hreg hb => ?_⟩
    obtain ⟨r₁, b₁⟩ := h₁ F P w hreg hb
    obtain ⟨r₂, b₂⟩ := h₂ F P w hreg hb
    obtain ⟨hmul, -, hnn, -, -⟩ := (hL F).1 w (P.pullback_section_to_ring x) (P.pullback_section_to_ring y)
    obtain ⟨-, h_32, -, -⟩ := (hL F).2.1 w N₁ N₂
    have h_first_component := ((hL F).2.1 w N₁ 1).1
    refine ⟨(germ_image_set P.pt).mul_mem r₁ r₂, ?_⟩
    rw [P.theta_factorization_at_base_point r₁ r₂, hmul, h_32]
    exact mul_le_mul b₁ b₂ ((hL F).1 w (P.pullback_section_to_ring y) 0).2.2.1 (zero_le_one.trans h_first_component)

end bounded_height_framework_2.distance_completeness

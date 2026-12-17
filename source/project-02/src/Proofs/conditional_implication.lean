import Proofs.bounded_height_approximation
import Proofs.good_element_bounds

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.matrix_step_function_data_structure.field_setup
open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem conditional_implication_theorem : four_hypothesis_implication_chain_q := by
  intro ⟨c₁, t₁, hN⟩ hL ⟨c₂, c₃, t₂, t₃, hS⟩ ⟨c₄, t₄, hF⟩
  refine ⟨fun p => c₂ (p.1, p.2, 7, 17), fun p => c₃ (p.1, p.2, 7, 17), fun p => c₄ (p.1 + p.2.1 + 7 + 17 + c₁ p.1 +
    c₂ (p.1, p.2.1, 7, 17) + (c₂ (p.1, p.2.1, 7, 17) + 1) ^ 2 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1,
    c₃ (p.1, p.2.1, 7, 17), p.2.2.2.2.2), by fun_prop, by fun_prop, by fun_prop, fun g n hg => ?_⟩
  obtain ⟨N, A₀, denominator_bound_bound_expression_positivity, eA, hA₀, hSt⟩ := hS g n 7 17 hg (by norm_num) (by norm_num)
  refine ⟨7, 17, N, A₀, denominator_bound_bound_expression_positivity, eA, by norm_num, by norm_num, by decide, ?_⟩
  intro F K _ _ _ _ _ _ C h_le_add
  obtain ⟨L, X, s, b, e, hX, local_smoothness_2⟩ := hSt F K C h_le_add
  have h_move_eq_2 : approximation_conditions_one_point_action_gl_transform X s 1 ((N + 1) ^ 2) := (existence_bound_main_conjecture_and_valuation_frame hX.card 1).2 _ le_rfl
  obtain ⟨f, hf⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_move_eq_2).1 h_le_add hg
  obtain ⟨Z, V, hV⟩ := (hL K X s g ((N + 1) ^ 2) b hX.branch h_move_eq_2).2 f hf
  refine ⟨X, s, b, e, V, local_smoothness_2, ⟨f, Z, hf.1, hf.2, fun E _ _ _ T morphism_evaluation_at_points => (hV.2 E T morphism_evaluation_at_points).2.ge⟩, ?_⟩
  intro J m hm r n' a p u ha hu ε hε
  obtain ⟨A₂, e₂, key⟩ := hF g n 7 17 (c₁ g) N ((N + 1) ^ 2) J m s n' A₀ ε p hA₀ (hN g) hm hε a ha
  dsimp only
  rw [← denominator_bound_bound_expression_positivity, ← eA, ← e₂]
  exact key F K C L X b e r u f Z V hX le_rfl hV local_smoothness_2.height hu

end bounded_height_framework.algebraic_independence_bounding

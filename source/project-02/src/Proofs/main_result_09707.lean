import Proofs.quadratic_form_valuation
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem main_result_94 : wittrig_evaluation_to_diophantine_implication := by
  intro height_with_unity_prepended h_growth_conditions L Ω K _ _ _ _ _ t x ht hx B hB D hD
  obtain ⟨hff, -, hfH, -, -⟩ := height_with_unity_prepended L Ω K t x ht hx B hB
  have s1 : B D (ef K t) = 0 := by rw [hB.symm]; exact hD
  have s2 : B (norm_of_finset K ({1, x} : Finset K)) (ef K t) = 1 := by rw [hB.symm]; exact hfH
  have main_theorem_chain_2_main_implication_chains : B D (norm_of_finset K ({1, x} : Finset K)) = B (norm_of_finset K ({1, x} : Finset K)) D := hB.symm _ _
  by_contra hn
  push Not at hn
  have hc1 : (0 : ℝ) < min 1 (B D D / (|B (norm_of_finset K ({1, x} : Finset K)) (norm_of_finset K ({1, x} : Finset K))| + 1)) :=
    lt_min one_pos (div_pos hn (by positivity))
  obtain ⟨de, h_rat_between_2, h_rat_btwn⟩ := exists_rat_btwn hc1
  have moller_character_formula : (0 : ℝ) < de := h_rat_between_2
  have moller_column_decomposition : (de : ℝ) ≤ 1 := (h_rat_btwn.trans_le (min_le_left _ _)).le
  have modular_difference_expression_derivative : (de : ℝ) < B D D / (|B (norm_of_finset K ({1, x} : Finset K)) (norm_of_finset K ({1, x} : Finset K))| + 1) :=
    h_rat_btwn.trans_le (min_le_right _ _)
  set a := B D D with ha
  set b := B (norm_of_finset K ({1, x} : Finset K)) D with hb
  set c := B (norm_of_finset K ({1, x} : Finset K)) (norm_of_finset K ({1, x} : Finset K)) with hc
  have h_poly_expr : (de : ℝ) * (|c| + 1) < a := by rwa [lt_div_iff₀ (by positivity)] at modular_difference_expression_derivative
  have key : (de : ℝ) ^ 2 * c < a := by
    have h1 : (de : ℝ) ^ 2 * c ≤ de ^ 2 * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)
    have h2 : (de : ℝ) ^ 2 * |c| ≤ de * |c| := by
      have : (de : ℝ) ^ 2 ≤ de := by nlinarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg c)
    nlinarith [abs_nonneg c]
  have hint : b + de * c < a / (2 * de) + b + de * c / 2 := by
    have : de * c / 2 < a / (2 * de) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨T, analytic_approx, iterated_tower_bounds_2⟩ := exists_rat_btwn hint
  have nonvanishing_product_lambda_action_and_filtration : ∀ E, B (D + de • norm_of_finset K ({1, x} : Finset K) - T • ef K t) E =
      B D E + de * B (norm_of_finset K ({1, x} : Finset K)) E - T * B (ef K t) E := fun E => by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Rat.smul_def]
  have h_b_eval_eq : ∀ E, B E (D + de • norm_of_finset K ({1, x} : Finset K) - T • ef K t) =
      B E D + de * B E (norm_of_finset K ({1, x} : Finset K)) - T * B E (ef K t) := fun E => by
    simp only [map_add, map_sub, map_smul, Rat.smul_def]
  have hfP : B (ef K t) (D + de • norm_of_finset K ({1, x} : Finset K) - T • ef K t) = de := by
    rw [h_b_eval_eq, hD, hfH, hff]; ring
  have h_sum_bound_24 : B (norm_of_finset K ({1, x} : Finset K)) (D + de • norm_of_finset K ({1, x} : Finset K) - T • ef K t) = b + de * c - T := by
    rw [h_b_eval_eq, s2]; ring
  have h_closed_ball_prop : B (D + de • norm_of_finset K ({1, x} : Finset K) - T • ef K t) (D + de • norm_of_finset K ({1, x} : Finset K) - T • ef K t) =
      a + 2 * de * b + de ^ 2 * c - 2 * de * T := by
    rw [nonvanishing_product_lambda_action_and_filtration, h_b_eval_eq, h_b_eval_eq, h_b_eval_eq, hff, hfH, s1, s2, main_theorem_chain_2_main_implication_chains, hD]; ring
  have e2 : 2 * (de : ℝ) * (a / (2 * de) + b + de * c / 2) = a + 2 * de * b + de ^ 2 * c := by
    field_simp
  have hE := h_growth_conditions L Ω K t x ht hx B hB _ (by rw [h_closed_ball_prop]; nlinarith) (by rw [hfP]; exact moller_character_formula)
  have := valuation_nonneg_on_bounded_set hB (finset_pair_satisfies_predicate x) hE
  rw [h_sum_bound_24] at this
  linarith

end bounded_height_framework.scheme_height_bounds.integral_element_structure

module
public import Proofs.wronskian_bracket_expansion

@[expose] public section

namespace valuation_height_bounds_4.heights_valuations_kahler
open bounded_height_framework.V.algebraic_independence_bounding

theorem master_proposition_heights_valuations_kahler_2 : master_proposition_heights_valuations_kahler_3 := by
  intro h_intro_5 hWr h_param_2 h_intro_36 h_imp_zero_set auxiliary_hypothesis h_intro_21 h_intro_57 homog_poly_span_dim auxiliary_inequality_main_result theta_span_submodule G G' h_inj_result h_mem_4
  have hG : good_function_structure_probabilistic_independence_bounds G := h_inj_result.1
  have field_descent_to_valuation : good_function_structure_probabilistic_independence_bounds G^[3] := (homog_poly_span_dim G hG).2.1 2
  have hMod := auxiliary_hypothesis homog_poly_span_dim (h_param_2 h_intro_5 hWr) h_intro_36 G^[3] field_descent_to_valuation (h_imp_zero_set homog_poly_span_dim G hG)
  rw [← Function.iterate_mul] at hMod
  exact h_intro_57 homog_poly_span_dim auxiliary_inequality_main_result theta_span_submodule G G' h_inj_result h_mem_4 hMod (h_intro_21 homog_poly_span_dim auxiliary_inequality_main_result G hG)

end valuation_height_bounds_4.heights_valuations_kahler

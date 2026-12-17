module
public import Proofs.wronskian_bracket_expansion

@[expose] public section

namespace valuation_height_bounds_3.heights_valuations_kahler
open bounded_height_framework.V.algebraic_independence_bounding

theorem master_proposition_heights_valuations_kahler_2 : master_proposition_heights_valuations_kahler_3 := by
  intro h_intro_8 hWr h_param_2 h_intro_41 h_imp_zero_set auxiliary_hypothesis h_intro_27 h_intro_77 homog_poly_span_dim auxiliary_inequality_main_result theta_span_submodule_2 G G' h_inj_result h_mem_5
  have hG : good_function_structure_probabilistic_independence_bounds G := h_inj_result.1
  have field_descent_to_valuation : good_function_structure_probabilistic_independence_bounds G^[3] := (homog_poly_span_dim G hG).2.1 2
  have hMod := auxiliary_hypothesis homog_poly_span_dim (h_param_2 h_intro_8 hWr) h_intro_41 G^[3] field_descent_to_valuation (h_imp_zero_set homog_poly_span_dim G hG)
  rw [← Function.iterate_mul] at hMod
  exact h_intro_77 homog_poly_span_dim auxiliary_inequality_main_result theta_span_submodule_2 G G' h_inj_result h_mem_5 hMod (h_intro_27 homog_poly_span_dim auxiliary_inequality_main_result G hG)

end valuation_height_bounds_3.heights_valuations_kahler

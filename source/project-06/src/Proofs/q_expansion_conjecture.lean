module
public import Proofs.q_expansion_conjecture_2
public import Proofs.modular_form_approximation
public import Proofs.mv_polynomial_symm_approx

@[expose] public section

namespace valuation_height_bounds_3

theorem single_function_q_expansion_conjecture_valuation_height_bounds_5_2 : single_function_q_expansion_conjecture_valuation_height_bounds_5_3 := by
  intro A _ _ I N a c f hN hf hc he
  exact ModularForm.qexp_modular_form_polynomial_approximation I hN hf hc he

theorem vector_q_expansion_conjecture_valuation_height_bounds_5_2 : vector_q_expansion_conjecture_valuation_height_bounds_5_3 := by
  intro A _ _ I ι _ F N b c hN hF hc he k
  exact ModularForm.esymm_modular_forms_polynomial_approximation I hN hF hc he k

theorem two_variable_q_expansion_conjecture_valuation_height_bounds_5_2 : two_variable_q_expansion_conjecture_valuation_height_bounds_5_3 := by
  intro A _ _ I N a b c f hN hτ hσ hc he
  exact ModularForm.modular_form_polynomial_approximation I hN hτ hσ hc he

end valuation_height_bounds_3

import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

theorem base_case_algebraic_closure_condition : alg_closed_char_zero_rational_function_condition_alias := by
  intro k _ hk hc
  refine ⟨hk, hc, RatFunc.X, RatFunc.transcendental_X, ?_⟩
  have : FunctionField k (RatFunc k) := Module.Finite.self (RatFunc k)
  exact FunctionField.FiniteDimensional.adjoin_X

end bounded_height_framework.reduced_basis_valuation

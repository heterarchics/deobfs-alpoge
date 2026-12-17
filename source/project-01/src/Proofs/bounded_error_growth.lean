import Proofs.diophantine_approx_bound_5

namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open diophantine_approximation_height_bounds

def bounded_error_with_log_growth_algebraic_number_theory_minkowski : Prop := ∀ (P : diophantine_approximation_height_bounds.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.decomposition_property m k (f i)) →
  ∀ ε > 0, ∃ (U : P.FinitelyGeneratedSubalgebra f) (B : ℕ), ∀ d : ℕ,
    P.height_bound_property m k U d ε fun L => B * ((1 + Real.log d) ^ B + L / d)

def bounded_error_with_linear_growth : Prop := ∀ (P : diophantine_approximation_height_bounds.Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.decomposition_property m k (f i)) →
  ∀ ε > 0, ∃ (U : P.FinitelyGeneratedSubalgebra f) (C : ℝ), ∀ d : ℕ, P.height_bound_property m k U d ε fun L => C * (1 + L)

end bounded_height_framework_2.algebraic_number_theory_minkowski

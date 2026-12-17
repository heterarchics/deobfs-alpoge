import Proofs.diophantine_approx_bound_5

namespace bounded_height_framework_2.independent_pair_structure
open diophantine_approximation_height_bounds

def uniform_bounded_degree_prop : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.decomposition_property m k (f i)) →
  ∀ ε > 0, ∃ (U : P.FinitelyGeneratedSubalgebra f) (B : ℝ), ∀ d, ∃ C : ℝ, P.height_bound_property m k U d ε fun L => B * (L / d) + C

end bounded_height_framework_2.independent_pair_structure

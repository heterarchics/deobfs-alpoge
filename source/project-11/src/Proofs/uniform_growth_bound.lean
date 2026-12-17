import Proofs.abc_height_conjecture
import Proofs.diophantine_approximation_decomposition

namespace multivariate_polynomial_homogeneous

open diophantine_approximation_height_bounds

theorem pointwise_implies_uniform_linear_growth_bound (h : pointwise_linear_growth_bound) : uniform_linear_growth_bound :=
  fun P m k N f hf d ε hε =>
    let ⟨U, hU⟩ := h P m k N f hf ε hε
    let ⟨C, hC⟩ := hU d
    ⟨U, C, hC⟩

end multivariate_polynomial_homogeneous

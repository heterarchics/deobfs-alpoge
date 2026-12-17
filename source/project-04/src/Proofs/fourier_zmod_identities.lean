module
public import Proofs.gauss_sum_matrix_identity
public import Proofs.matrix_exp_sum_identity

@[expose] public section

namespace valuation_height_bounds_4

theorem fourier_analytic_identities_hold : fourier_analytic_identities := by
  intro p _
  exact ⟨gauss_sum_matrix_identity, fun ψ hψ X => matrix_exponential_sum_identity hψ X⟩

end valuation_height_bounds_4

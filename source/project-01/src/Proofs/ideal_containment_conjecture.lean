module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.polynomial_ideal_vanishing

def ideal_containment_conjecture : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < g → 0 < M →
  is_admissible_theta τ → (∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z ≠ 0) → DenseRange (affine_transform τ) →
  (∀ c, Differentiable ℂ fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) →
  extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M ≤
    Ideal.map (MvPolynomial.map (algebraMap dual_algebraic_closure_Q ℂ)) (extended_vanishing_ideal dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q ℂ) τ M)

end bounded_height_framework_2.gaussian_theta_transformations.Dual.polynomial_ideal_vanishing

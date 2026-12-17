import Proofs.iterate_power_lift

section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

variable (G : ℕ → ℕ)

def log_height_bounds_2 : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ]
    (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), bounded_univariate_poly_of_mv g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def log_height_coefficient : Prop := ∀ G G', Lift G G' → height_growth_bound_algebraic_independence_bounding G → log_height_bounds_2 G'

end bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds

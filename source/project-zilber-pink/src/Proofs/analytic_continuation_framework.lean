import Proofs.analytic_fiber_lifting

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework
open MvPolynomial Metric

def lifting_specialization_existence : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P Q : MvPolynomial σ ℂ), growth_param_conditions R → complex_invariance R S →
  ¬ {z | ∃ b, S b ∧ eval b Q ≠ 0 ∧ z * eval b Q = eval b P}.Countable →
  ∃ c : ℂ → σ → ℂ, DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧ eval (c 0) Q ≠ 0 ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def implication_to_analytic_homogeneous_polynomial_framework : Prop := schmidt_subspace_theorem_analytic_homogeneous_polynomial_framework → rank_transfer_property

end fast_growing_bounds_algebraic.analytic_homogeneous_polynomial_framework

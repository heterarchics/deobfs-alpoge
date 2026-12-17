import Proofs.algebraic_independence_bounding
import Proofs.poly_eval_variable_split
import Proofs.height_bound_generator_system

section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.integral_over_ideal
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame)
open Fintype (card)

structure field_structure_field_extension_transfer (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, bounded_dependence_with_constant g y (c j)) ∧ (∀ l, bounded_dependence_with_constant g y (w l)) ∧ ∀ i, bounded_dependence_with_constant g y (X.T i)

variable (G : ℕ → ℕ)

end bounded_height_framework.V.algebraic_independence_bounding.Field

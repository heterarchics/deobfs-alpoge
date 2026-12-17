module
public import Proofs.jacobian_poly_splitting

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.bounded_complexity_framework

def derivation_jacobian_property : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ),
  ∃ D : {i // i ∉ T} → Derivation ℤ (MvPolynomial ι ℤ) (MvPolynomial ι ℤ),
    ∀ k j : {i // i ∉ T}, D k (ρ j) = if k = j then (jacobian_matrix_of_polynomials T ρ).det else 0

def main_implication_chain_jacobian : Prop := jacobian_determinant_nonvanishing_jacobian_criterion_and_polynomial_splitting → derivation_jacobian_property → derivation_evaluation_formula →
  split_polynomial_degree_bound → split_vars_ring_homomorphism → evaluation_complexity_bound_bounded_complexity_framework_3

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.bounded_complexity_framework

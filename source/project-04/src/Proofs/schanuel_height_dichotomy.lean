import Proofs.height_bound_dichotomy
import Proofs.transcendence_height_bounds_5
import Proofs.valuation_transcendence_heights
import Proofs.schanuel_height_framework

noncomputable section

namespace bounded_height_framework.algebraic_independence_derivations

open MvPolynomial NumberField Module Height V.extended_scheme_height_properties V.algebraic_independence_bounding transcendence_height_bounds main_multivariable_approximation transcendence_height_bounds_2

def bounded_degree_algebraic_independence_prop : Prop := ∀ (M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : transcendence_data_transcendence_height_bounds_2 M) (f : Fin (X.n + 1) → X.K),
  0 < X.n → 0 < m → (∀ i, X.bounded_degree_polynomial_family B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
    linear_independence_bound_property_transcendence_height_bounds_3 X B ((X.n * m) ^ X.n)

def step_finite_decomposition (m₀ : ℕ → ℕ) : Prop := ∀ (M : ℕ) (X : transcendence_data_transcendence_height_bounds_2 M), 0 < X.n → computable_polynomial_axioms_and_schanuel.height_bound_ackermann_19_transcendence_schanuel X.K →
  ∃ f : Fin (X.n + 1) → X.K, (∀ i, valuation_transcendence.integrality_condition_valuation_transcendence X (m₀ X.n) (f i)) ∧
    AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def transcendence_degree_implies_schanuel_condition_algebraic_independence_derivations_3_3 : Prop := ∀ (M : ℕ) (X : transcendence_data_transcendence_height_bounds_2 M), satisfies_global_condition ℚ X.K X.n → computable_polynomial_axioms_and_schanuel.height_bound_ackermann_19_transcendence_schanuel X.K

def main_implication_chain_to_schanuel : Prop := property_v_finite_subalgebra_cover → differential_form_valuation_to_prime_transfer → computable_polynomial_axioms_and_schanuel.number_field_and_isomorphism_invariance → transcendence_degree_implies_schanuel_condition_algebraic_independence_derivations_3_3

def field_nonvanishing_polynomial (G : ℕ → ℕ) : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F),
  y 0 = 1 → logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : transcendence_data_transcendence_height_bounds_2 M, 0 < X.n ∧
    X.size_bound_class (G g) ∧ val_in_adjoin X.x y ∧ (∀ ρ, main_estimates_and_descent g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ computable_polynomial_axioms_and_schanuel.height_bound_ackermann_19_transcendence_schanuel X.K

def homogeneous_vanishing_implies_adjoin_schanuel : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N), commutative_image_property S → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → computable_polynomial_axioms_and_schanuel.height_bound_ackermann_19_transcendence_schanuel (IntermediateField.adjoin k (Set.range y))

def second_chain_to_homogeneous_vanishing_adjoin : Prop := ideal_membership_implication → computable_polynomial_axioms_and_schanuel.number_field_and_isomorphism_invariance → homogeneous_vanishing_implies_adjoin_schanuel

def lift_construction : Prop := computable_polynomial_axioms_and_schanuel.number_field_and_isomorphism_invariance → computable_polynomial_axioms_and_schanuel.homogeneous_polynomial_adjoin_condition → homogeneous_vanishing_implies_adjoin_schanuel →
  ∀ G, field_nonvanishing_polynomial G → auxiliary_height_bound_extended fun g => G (g + 1)

end bounded_height_framework.algebraic_independence_derivations

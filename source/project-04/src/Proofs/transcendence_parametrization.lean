import Proofs.ackermann_height_dichotomy
import Proofs.valuation_subring_cover

noncomputable section

namespace bounded_height_framework.transcendence_schanuel

open MvPolynomial NumberField Module Height V.extended_scheme_height_properties V.algebraic_independence_bounding transcendence_height_bounds main_multivariable_approximation transcendence_height_bounds_2

variable {M r : ℕ}

def is_affine_chart_center (X : transcendence_data_transcendence_height_bounds_2 M) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) ∧ X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O

def exists_nonvanishing_homogeneous (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1

def admits_good_parametrization (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : Prop := ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K),
  (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) ∧ ∀ i O b, is_affine_chart_center X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation (f i) ≤ O.valuation (X.max_det_abs u) ^ m ∧ (exists_nonvanishing_homogeneous X B O b → ∀ l, O.valuation (u l) = 1)

def main_implication_statement_transcendence_schanuel : Prop := ∀ (M r N s d : ℕ) (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (k : Type) [Field k]
  [NumberField k] [Algebra k X.K] (g : Fin s → MvPolynomial (Fin N) k) (x : Fin N → X.K), 0 < X.n →
  cone_bound_implication_chain.good_decomposition_property g d x X.n → (∀ O b, is_affine_chart_center X O b → exists_nonvanishing_homogeneous X B O b → cone_bound_implication_chain.bounded_evaluation_condition_cone_bound_implication_chain g d x O) → admits_good_parametrization X B

def conditional_main_result_transcendence_schanuel : Prop := property_v_evaluation_determinant → main_implication_statement_transcendence_schanuel

def homogeneous_case_implication : Prop := main_implication_statement_transcendence_schanuel → ∀ (M r e : ℕ) (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), 0 < X.n →
  (∀ j, (B j).IsHomogeneous e) → multivariate_polynomial_condition_via_rational_map X B e → admits_good_parametrization X B

def step_finite_decomposition (m₀ : ℕ → ℕ) : Prop := ∀ (M r : ℕ) (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  0 < X.n → (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → admits_good_parametrization X B →
    ∃ f : Fin (X.n + 1) → X.K, (∀ i, X.bounded_degree_polynomial_family B (m₀ X.n) 0 (f i)) ∧
      AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def field_nonvanishing_polynomial (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  bounded_degree_polynomial_system g B e ![] → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * fiber_card B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : transcendence_data_transcendence_height_bounds_2 M, 0 < X.n ∧ X.size_bound_class (G g) ∧ val_in_adjoin X.x y ∧
        (∀ ρ, main_estimates_and_descent g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ admits_good_parametrization X B

def lift_construction : Prop := property_v_rational_descent → cone_bound_implication_chain.homogeneous_nonvanishing_implies_witness → main_implication_statement_transcendence_schanuel →
  ∀ G G', Lift G G' → field_nonvanishing_polynomial G → auxiliary_height_bound_extended G'

end bounded_height_framework.transcendence_schanuel

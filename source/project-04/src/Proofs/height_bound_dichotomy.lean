import Proofs.multiplicity_height_bounds
import Proofs.multivariable_approximation

noncomputable section

namespace bounded_height_framework.algebraic_independence_derivations

open MvPolynomial NumberField Module Height V.extended_scheme_height_properties V.algebraic_independence_bounding transcendence_height_bounds main_multivariable_approximation transcendence_height_bounds_2

def nonvanishing_solution_set_algebraic_independence_derivations_3 {M : ℕ} {R : Type} [CommRing R] (θ : R) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)) :
    Set (Fin (M + 1) → R) := {y | y ≠ 0 ∧ ∀ P ∈ E, extend_eval_to_K θ y P = 0}

variable (G : ℕ → ℕ)

def height_bound_with_polynomials_algebraic_independence_derivations_3 : Prop := ∀ (g M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : transcendence_data_transcendence_height_bounds_2 M)
  (f : Fin (X.n + 1) → X.K), bounded_degree_polynomial_system g B e ![] → X.size_bound_class g → 0 < m → m ≤ g → (∃ j, aeval X.x (B j) ≠ 0) →
  (∀ i, X.bounded_degree_polynomial_family B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), val_in_adjoin X.x y → bounded_algebraic_dependence (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * fiber_card B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_bound_simple : Prop := ∀ (g M : ℕ) (X : transcendence_data_transcendence_height_bounds_2 M), M ≤ g → X.size_bound_class g → satisfies_global_condition ℚ X.K X.n →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), val_in_adjoin X.x y → bounded_algebraic_dependence (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxiliary_dichotomy_with_ackermann : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 →
  logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : transcendence_data_transcendence_height_bounds_2 M, 0 < X.n ∧ X.size_bound_class (G g) ∧
    val_in_adjoin X.x y ∧ (∀ ρ, main_estimates_and_descent g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ satisfies_global_condition ℚ X.K X.n

def auxiliary_height_bound_extended : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)), M ≤ g →
  (∀ P ∈ E, ∃ a, separated_uniform_bound g a P) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : F), bounded_algebraic_dependence g ![θ] →
    ∀ y ∈ nonvanishing_solution_set_algebraic_independence_derivations_3 θ E, (commutative_image_property (nonvanishing_solution_set_algebraic_independence_derivations_3 (σ θ) E) ∨ ∃ (s a : ℕ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ),
      separated_uniform_bound s a h ∧ extend_eval_to_K θ y h ≠ 0 ∧ separated_set_condition (nonvanishing_solution_set_algebraic_independence_derivations_3 (σ θ) E) {x | extend_eval_to_K (σ θ) x h = 0}) →
      logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def orbit_quotient_type : Prop := height_bound_with_polynomials_algebraic_independence_derivations_3 fun g => ack 19 (g + 5)

def height_bound_ackermann_19_transcendence_schanuel : Prop := height_bound_simple fun g => ack 19 (g + 5)

def schneider_transcendence_height : Prop := auxiliary_dichotomy_with_ackermann fun g => ack 21 (g + 5)

def main_multivariable_approximation : Prop := auxiliary_height_bound_extended fun g => ack 21 (g + 6)

end bounded_height_framework.algebraic_independence_derivations

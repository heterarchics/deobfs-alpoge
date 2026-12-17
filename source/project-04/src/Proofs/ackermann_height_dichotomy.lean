import Proofs.multiplicity_height_bounds
import Proofs.tensor_decomposition_cover

noncomputable section

namespace bounded_height_framework.transcendence_schanuel

open MvPolynomial NumberField Module Height V.extended_scheme_height_properties V.algebraic_independence_bounding transcendence_height_bounds main_multivariable_approximation transcendence_height_bounds_2

def multivariate_polynomial_condition_via_rational_map {M r : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : ℕ) : Prop :=
  cone_bound_implication_chain.good_decomposition_property (fun j => map (algebraMap ℤ ℚ) (B j)) e X.x X.n

variable (G : ℕ → ℕ)

def height_bound_simple : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : transcendence_data_transcendence_height_bounds_2 M),
  bounded_degree_polynomial_system g B (fun _ => e) ![] → X.size_bound_class g → (∃ j, aeval X.x (B j) ≠ 0) → multivariate_polynomial_condition_via_rational_map X B e →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), val_in_adjoin X.x y → bounded_algebraic_dependence (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * fiber_card B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxiliary_dichotomy_with_ackermann : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), bounded_degree_polynomial_system g B (fun _ => e) ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * fiber_card B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : transcendence_data_transcendence_height_bounds_2 M, 0 < X.n ∧ X.size_bound_class (G g) ∧ val_in_adjoin X.x y ∧
        (∀ ρ, main_estimates_and_descent g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ multivariate_polynomial_condition_via_rational_map X B e

def auxiliary_height_bound_extended : Prop := ∀ (g M r s e a' t : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ), M + r ≤ g →
  (∀ i, separated_uniform_bound g (a i) (E i)) → (∀ j, separated_uniform_bound g e (B j)) → separated_uniform_bound t a' h →
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F), bounded_algebraic_dependence g ![(θ : F)] →
    separated_set_condition (span_set (σ θ) E B) {x | extend_eval_to_K (σ θ) x h = 0} → ∀ y ∈ span_set (θ : F) E B, extend_eval_to_K (θ : F) y h ≠ 0 →
      logHeight y ≤ G g * boundary_data (θ : F) B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_bound_ackermann_19_transcendence_schanuel : Prop := height_bound_simple fun g => ack 19 (g + 5)

def schneider_transcendence_height : Prop := auxiliary_dichotomy_with_ackermann fun g => ack 21 (g + 5)

def main_multivariable_approximation : Prop := auxiliary_height_bound_extended fun g => ack 21 (g + 5)

end bounded_height_framework.transcendence_schanuel

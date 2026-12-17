import Proofs.transcendence_height_bounds_4

noncomputable section

namespace bounded_height_framework.valuation_transcendence

open MvPolynomial NumberField Module Height V.extended_scheme_height_properties V.algebraic_independence_bounding transcendence_height_bounds

variable {M : ℕ}

def det_ratio_def (X : transcendence_data_transcendence_height_bounds_2 M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i)).det

def integrality_condition_valuation_transcendence (X : transcendence_data_transcendence_height_bounds_2 M) (m : ℕ) (f : X.K) : Prop := ∀ O : ValuationSubring X.K, n_residue_valuation_subring ℚ X.n O →
  ∃ u : Fin X.n → X.K, (∀ l, u l ∈ O) ∧ det_ratio_def X u ≠ 0 ∧ f / det_ratio_def X u ^ m ∈ O

def growth_param_conditions (X : transcendence_data_transcendence_height_bounds_2 M) (m : ℕ) : Prop := ∃ q : X.K, q ≠ 0 ∧ ∀ i, integrality_condition_valuation_transcendence X m (X.x i * q)

def p_adic_sequence_vanishing (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ) (F : Type) [Field F] :
    Set (Fin (M + 1) → F) := {z | z 0 = 1 ∧ (∀ P ∈ E, aeval z P = 0) ∧ aeval z ρ ≠ 0}

variable (G : ℕ → ℕ)

def height_bound_main_estimate : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : transcendence_data_transcendence_height_bounds_2 M) (q : X.K), bounded_degree_polynomial_system g B e p → X.size_bound_class g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.bounded_degree_polynomial_family B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), val_in_adjoin X.x y →
    bounded_algebraic_dependence (G g) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤ m * fiber_card B e y +
      (k + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def finite_set_height_bound_valuation_transcendence : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ),
  M ≤ g → (∀ P ∈ E, main_estimates_and_descent g P) → (∀ (F : Type) [Field F] [NumberField F], (p_adic_sequence_vanishing E ρ F).Finite) →
  (∀ X : transcendence_data_transcendence_height_bounds_2 M, 2 ≤ X.n → X.x ∈ p_adic_sequence_vanishing E ρ X.K → ∃ m ≤ g, growth_param_conditions X m) →
  ∀ (F : Type) [Field F] [NumberField F], ∀ y ∈ p_adic_sequence_vanishing E ρ F,
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def equal_sums_powers_main : Prop := (height_bound_main_estimate fun g => ack 18 (g + 5)) ∧ finite_set_height_bound_valuation_transcendence fun g => ack 20 (g + 5)

end bounded_height_framework.valuation_transcendence

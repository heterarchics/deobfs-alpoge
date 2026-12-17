import Proofs.transcendence_height_bounds_4

noncomputable section

namespace bounded_height_framework.transcendence_height_bounds

open MvPolynomial NumberField Module Height V.algebraic_independence_bounding

variable {M r N : ℕ}

def transcendence_data_transcendence_height_bounds_2.reduction_axioms (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (v : Fin N → X.K) : Prop :=
  ∃ (s : ℕ) (q : X.K), 0 < s ∧ q ≠ 0 ∧ ∀ i, X.bounded_degree_polynomial_family B (m * s) (k * s) (v i ^ s * q)

def transcendence_data_transcendence_height_bounds_2.parametric_family_condition (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (a b : ℕ) (v : Fin N → X.K) : Prop :=
  ∀ t, X.reduction_axioms B (a * t) (b * t + 1) fun i => v i ^ t

def main_inductive_step_transcendence_height_bounds_2 : Prop := ∀ (M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : transcendence_data_transcendence_height_bounds_2 M)
  (v : Fin N → X.K), (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → X.reduction_axioms B m k v →
    ∃ q ≠ (0 : X.K), ∀ i, X.bounded_degree_polynomial_family B (m + 1) (k + (X.n + 1)) (v i * q)

variable (G : ℕ → ℕ)

def height_bound_via_transfer_transcendence_height_bounds_2 : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : transcendence_data_transcendence_height_bounds_2 M), bounded_degree_polynomial_system g B e p → X.size_bound_class g → a + b ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → (X.parametric_family_condition B a b fun i => aeval X.x (p i)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), val_in_adjoin X.x y →
    bounded_algebraic_dependence (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      (a + 1 / (g + 1) : ℝ) * (fiber_card B e y + Real.log |(discr F : ℝ)|) + (b + 1 / (g + 1) : ℝ) * logHeight y +
        G (g + finrank ℚ F)

def height_bound_direct : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ), bounded_degree_polynomial_system g B e p → a + b ≤ g →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : transcendence_data_transcendence_height_bounds_2 M, 0 < X.n → val_in_adjoin X.x y → (∀ ρ, main_estimates_and_descent g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      X.parametric_family_condition B a b fun i => aeval X.x (p i)) →
    logHeight (fun i => aeval y (p i)) ≤ (a + 1 / (g + 1) : ℝ) * (fiber_card B e y + Real.log |(discr F : ℝ)|) +
      (b + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F)

def height_bounds_conjunction : Prop := Computable (iterated_99_composition const) ∧ height_bound_via_transfer_transcendence_height_bounds_2 (iterated_99_composition const) ∧ height_bound_direct (iterated_99_composition const)

end bounded_height_framework.transcendence_height_bounds

import Proofs.projective_function_field
import Proofs.fast_growing_dependence_bounds

noncomputable section

namespace bounded_height_framework.transcendence_height_bounds

open MvPolynomial NumberField Module Height IsDedekindDomain V.extended_scheme_height_properties V.algebraic_independence_bounding

structure transcendence_data_transcendence_height_bounds_2 (M : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  x : Fin (M + 1) → K
  T : Fin n → Fin (M + 1)
  D : Basis (Fin n) K (Derivation ℚ K K)
  one : x 0 = 1
  top : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  basis : IsTranscendenceBasis ℚ (x ∘ T)
  dual : ∀ i j, D i (x (T j)) = if i = j then 1 else 0

attribute [instance] transcendence_data_transcendence_height_bounds_2.field transcendence_data_transcendence_height_bounds_2.charZero

variable {M r : ℕ}

def transcendence_data_transcendence_height_bounds_2.size_bound_class (X : transcendence_data_transcendence_height_bounds_2 M) (g : ℕ) : Prop := ∀ b, bounded_dependence_with_constant g (X.x ∘ X.T) (X.x b)

def transcendence_data_transcendence_height_bounds_2.max_det_abs (X : transcendence_data_transcendence_height_bounds_2 M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i) / u i).det

def transcendence_data_transcendence_height_bounds_2.bounded_degree_polynomial_family (X : transcendence_data_transcendence_height_bounds_2 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (f : X.K) : Prop :=
  ∀ (O : ValuationSubring X.K) (b : Fin (M + 1)), n_residue_valuation_subring ℚ X.n O → X.x b ≠ 0 → (∀ i, X.x i / X.x b ∈ O) →
    ∃ u : Fin X.n → X.K, X.max_det_abs u ≠ 0 ∧ f / (X.x b ^ k * X.max_det_abs u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) → ∀ l, O.valuation (u l) = 1)

def fiber_card (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {F : Type} [Field F] [NumberField F]
    (y : Fin (M + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ j, ∃ b, v.valuation F (aeval y (B j)) < v.valuation F (y b) ^ e j),
    Real.log (Ideal.absNorm v.asIdeal)

def bounded_degree_polynomial_system (g : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) {N : ℕ}
    (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) : Prop :=
  M + r + N ≤ g ∧ (∀ j, (B j).IsHomogeneous (e j) ∧ main_estimates_and_descent g (B j)) ∧ ∀ i, main_estimates_and_descent g (p i)

variable (G : ℕ → ℕ)

def main_height_inequality_transcendence_height_bounds_2 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : transcendence_data_transcendence_height_bounds_2 M) (q : X.K), bounded_degree_polynomial_system g B e p → X.size_bound_class g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.bounded_degree_polynomial_family B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), val_in_adjoin X.x y →
    bounded_algebraic_dependence (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * (fiber_card B e y + Real.log |(discr F : ℝ)|) + (k + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F)

def parametric_height_inequality : Prop := ∀ (g M r N : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (α β : ℝ), bounded_degree_polynomial_system g B e p → 0 ≤ α → 0 ≤ β →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : transcendence_data_transcendence_height_bounds_2 M, 0 < X.n → val_in_adjoin X.x y → (∀ ρ, main_estimates_and_descent g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      ∃ (j m k : ℕ) (q : X.K), 0 < j ∧ j + m + k ≤ g ∧ m ≤ α * j ∧ k ≤ β * j ∧ q ≠ 0 ∧
        ∀ i, X.bounded_degree_polynomial_family B m k (aeval X.x (p i) ^ j * q)) →
    logHeight (fun i => aeval y (p i)) ≤
      α * (fiber_card B e y + Real.log |(discr F : ℝ)|) + (β + 1 / (g + 1)) * logHeight y + G (g + finrank ℚ F)

def const : ℕ → ℕ := iterated_99_composition^[24] fun b => ack (4 * b + 21) (b + 5)

def equal_sums_powers_main : Prop := Computable const ∧ main_height_inequality_transcendence_height_bounds_2 const ∧ parametric_height_inequality const

end bounded_height_framework.transcendence_height_bounds

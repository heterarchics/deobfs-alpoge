module
public import Proofs.vojta_height_conjectures

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField Module Polynomial

def rational_distance_set (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ t : ℚ, dist p q = t

def quadratic_field_conjecture : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → vojta_for_field F

def quadratic_recurrence_characterization : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ x : ℕ → ℤ,
    (∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) →
      ∃ c : ℤ, ∀ i < M, x i ^ 2 = ((i : ℤ) + c) ^ 2

def monic_polynomial_evaluation_nonrepresentability : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable →
      ¬ ∀ i : ℕ, i < M → squarefree_2 (f.eval (i : ℤ))

def monic_power_detection : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (∀ i < M, ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + C c) ^ r

def nonzero_poly_vanishing_on_set : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S →
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
      ∀ p ∈ S, MvPolynomial.eval (fun i => p i) P = 0

def set_not_dense : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S → ¬ Dense S

def sublinear_error_vojta_implies_quadratic_recurrence_characterization : Prop := sublinear_error_vojta_conjecture → quadratic_recurrence_characterization

def sublinear_error_vojta_implies_monic_polynomial_nonrepresentability : Prop := sublinear_error_vojta_conjecture → monic_polynomial_evaluation_nonrepresentability

def implication_to_monic_power : Prop := sublinear_error_vojta_conjecture → monic_power_detection

def implication_to_vanishing_valuation_height_bounds_5_2 : Prop := quadratic_field_conjecture → nonzero_poly_vanishing_on_set

def implication_to_vanishing_valuation_height_bounds_5_3 : Prop := linear_error_vojta_conjecture → nonzero_poly_vanishing_on_set

def implication_to_not_dense : Prop := linear_error_vojta_conjecture → set_not_dense

end valuation_height_bounds_4

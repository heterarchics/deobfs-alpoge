import Proofs.number_field_counting_bounds
import Proofs.fiber_sum_radical_condition
import Proofs.adic_abs_product_formula
import Proofs.number_field_degree_bounds

section

noncomputable section
namespace bounded_height_framework.V.padic_derivative_nondegeneracy
open NumberField Module diophantine_approximation_height_bounds Polynomial Matrix
open Fintype (card)

def matrix_det_of_places {Φ : Type} {s : ℕ} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : ℚ := (Matrix.of fun a k => μ (I k) a).det

def bounded_by_V {Φ : Type} {s : ℕ} (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) : Prop :=
  ∀ (a : InfinitePlace ℚ → Fin s → Φ) (b : FinitePlace ℚ → Fin s → Φ), (∀ w, matrix_det_of_places μ (a w) ≠ 0) →
    (∀ w, matrix_det_of_places μ (b w) ≠ 0) → bounded_height_framework.V.weighted_log_height (matrix_det_of_places μ) (fun I k => f (I k)) a b ≤ V

def padic_condition_M_f {Φ : Type} {s : ℕ} (M : ℕ) (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (v : Fin s → ℚ) : Prop :=
  ∀ (φ : Φ) (q : ℕ), q.Prime → padicNorm q (v ⬝ᵥ μ φ) ≤ if q ∣ M ∨ padicNorm q (f φ) = 1 then 1 else q

def padic_norm_det_expansion : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (ν : Φ → Fin s → ℚ) (V : ℝ),
  (∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν)) →
  (∀ b : Nat.Primes → Fin s → Φ, (∀ q, matrix_det_of_places ν (b q) ≠ 0) → ∑ᶠ q, Real.log (multivariate_polynomial_homogeneous.seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup (some q) (matrix_det_of_places ν (b q))) ≤ V) →
    ∃ (C : ℕ) (cl : (Fin s → ℤ) → Fin C), (C : ℝ) ≤ Real.exp V ∧
      ∀ y y', cl y = cl y' → ∀ φ, ∃ t : ℤ, (fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ = t

def collision_existence : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) (M ρ C : ℕ)
  (coloring_exists : (Fin s → ℚ) → Fin C), (∀ φ, f φ ≠ 0) → 0 < M → bounded_by_V f μ V → C * M * Real.exp V < ρ ^ s →
    ∃ v v', v ≠ v' ∧ coloring_exists v = coloring_exists v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧ padic_condition_M_f M f μ (v - v')

def number_field_generator_bound_padic_derivative_nondegeneracy : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, multivariate_polynomial_homogeneous.valuation_radical_condition.radical_condition m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨ ∃ z, multivariate_polynomial_homogeneous.valuation_radical_condition.good_tuple_structure_density_approximation_conditions m π z ∧
      ‖z‖ ≤ Real.exp ((2 * (n + 1) + multivariate_polynomial_homogeneous.number_field_height_witt.cubic_degree_bound_number_field_height_witt (n + 1) : ℕ) * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def padic_height_vanishing : Prop := multivariate_polynomial_homogeneous.seminorm_approximation_pairings.finite_places_bijection.finite_places_bijection_primes → multivariate_polynomial_homogeneous.seminorm_approximation_pairings.modular_forms_eisenstein_galois.height_and_place_bounds → padic_norm_det_expansion → collision_existence

end bounded_height_framework.V.padic_derivative_nondegeneracy

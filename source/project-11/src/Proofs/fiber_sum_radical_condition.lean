import Proofs.number_field_discriminant_count_2
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

section

noncomputable section
namespace multivariate_polynomial_homogeneous.valuation_radical_condition
open NumberField Module Filter Polynomial

def fiber_sum_zero {n : ℕ} {F : Type} [Field F] (π : Fin n → Fin n) (y : Fin n → F) : Prop :=
  ∀ a, ∑ b ∈ Finset.univ.filter fun b => π b = a, y b = 0

def radical_condition (m : ℕ) (x : ℂ) : Prop := ∀ (R : ℚ[X]) (q k : ℕ), q.Prime → ¬ q ∣ m →
  IsIntegral ℤ (aeval x R ^ (k + 1) / q) → IsIntegral ℤ (aeval x R / q)

structure good_tuple_structure_density_approximation_conditions {n : ℕ} (m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ) : Prop where
  integral : IsIntegral ℤ (z 0)
  conjugate : ∀ x : ℂ, aeval x (minpoly ℚ (z 0)) = 0 ↔ ∃ b, z b = x
  fibre : fiber_sum_zero π z
  ne : z 0 ≠ 0
  least : ∀ R : ℚ[X], IsIntegral ℤ (aeval (z 0) R) → (fiber_sum_zero π fun b => aeval (z b) R) →
    ‖fun b => aeval (z b) R‖ < ‖z‖ → aeval (z 0) R = 0
  radical : radical_condition m (z 0)

def bounded_aeval_valuation_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (m q : ℕ)
  (x : F) (R : ℚ[X]), radical_condition m (τ x) → q.Prime → ¬ q ∣ m →
    (∀ w : FinitePlace F, w (q : F) < 1 → w (q * aeval x R) < 1) → ∀ w : FinitePlace F,
        w (q : F) < 1 → w (aeval x R) ≤ 1

def divisibility_implies_valuation_condition : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ) (x : K),
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → radical_condition m (σ x)

end multivariate_polynomial_homogeneous.valuation_radical_condition

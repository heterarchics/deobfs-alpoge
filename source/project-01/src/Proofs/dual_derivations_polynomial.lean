module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_derivations_frobenius
open MvPolynomial
open scoped NNReal

def dual_derivations_exist_dual_derivations_frobenius : Prop := ∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] (s : ultrametric_data) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F), dual_kaehler_jacobian_transcendence → dual_place_compatibility s v → matrix_submodule_retraction v T → ∃ D : Fin g → Derivation dual_algebraic_closure_Q F F,
    (∀ i j, D j (T i) = if i = j then 1 else 0) ∧ (∀ j f, v f ≤ 1 → v (D j f) ≤ 1) ∧
      ∀ j f, v f < 1 → v (D j f) < 1

def dual_polynomial_reduction : Prop := ∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] (s : ultrametric_data) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F) (P : MvPolynomial (Fin g) dual_algebraic_closure_Q), (∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c) → (∀ i, v (T i) ≤ 1) →
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) →
  (∀ m, s.v (P.coeff m) ≤ 1) → (∃ m, s.v (P.coeff m) = 1) → (∀ m, s.v (P.coeff m) = 1 → ∀ j, s.p ∣ m j) →
  0 < P.totalDegree → v (aeval T P) < 1 →
    ∃ Q : MvPolynomial (Fin g) dual_algebraic_closure_Q, (∀ m, s.v (Q.coeff m) ≤ 1) ∧ (∃ m, s.v (Q.coeff m) = 1) ∧
      Q.totalDegree < P.totalDegree ∧ v (aeval T Q) < 1

end bounded_height_framework_2.gaussian_theta_transformations.Dual.dual_derivations_frobenius

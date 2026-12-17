module
public import Proofs.integral_covering_existence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.extended_scheme_height_properties
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def ring_krull_dim_bound_statement : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
  A.FG → has_transcendence_basis k K n → ringKrullDim A ≤ n

def jacobian_criterion_local : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (n N : ℕ) (A : Subalgebra k K) (a : Fin N → A), Algebra.adjoin k (Set.range a) = ⊤ → has_transcendence_basis k K n →
    (∀ y : K, ∃ b s : K, b ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = b / s) → ∀ (m : Ideal A) [m.IsMaximal],
      IsRegularLocalRing (Localization.AtPrime m) →
        ∃ (g : Fin (N - n) → MvPolynomial (Fin N) k) (e : Fin (N - n) ↪ Fin N),
          (∀ i, aeval a (g i) = 0) ∧ aeval a (Matrix.of fun i j => pderiv (e j) (g i)).det ∉ m

def implies_jacobian_criterion : Prop := ring_krull_dim_bound_statement → jacobian_criterion_local

def valuation_ring_jacobian_property : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n N : ℕ) (y : Fin a → K) (x : Fin N → K),
  gen (Sum.elim y x) = ⊤ → ∀ (g : Fin (N - n) → MvPolynomial (Fin N) (gen y)) (e : Fin (N - n) ↪ Fin N),
    (∀ i, aeval x (g i) = 0) → aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det ≠ 0 →
      ∃ A : tale_chart_data y n, ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → (∀ i, x i ∈ O) →
        (aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det)⁻¹ ∈ O → ∀ i, A.x i ∈ O

def jacobian_valuation_implies_main_kahler_differential_scheme_theory_3 : Prop := jacobian_criterion_local → valuation_ring_jacobian_property → implication_to_covering

end bounded_height_framework.V.extended_scheme_height_properties

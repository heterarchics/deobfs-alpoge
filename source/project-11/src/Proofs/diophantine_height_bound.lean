import Proofs.auxiliary_height_bound
import Proofs.elimination_height_bound
import Proofs.pair_height_valuation_bound
import Proofs.fast_growing_dominance

noncomputable section

namespace multivariate_polynomial_homogeneous.height_bound_main

open bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds _root_.NumberField Height MvPolynomial Module

def auxiliary_theorem_statement (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      bounded_height_framework.V.algebraic_independence_bounding.trivial_square_zero_spec ρ x v → bounded_algebraic_dependence (e g) (x ∘ .inl) ∨
        ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
          (∀ w, bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant x v (a w) ≠ 0) → (∀ w, bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant x v (b w) ≠ 0) →
          bounded_height_framework.V.weighted_log_height (bounded_height_framework.V.algebraic_independence_bounding.cauchy_determinant x v) (fun I s => x (I s)) a b ≤
            (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
              C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def log_height_bound_height_bound_main_2 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    bounded_algebraic_dependence (e g) x ∨
      logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
        (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          bounded_height_framework.V.height_bound_specialization.log_abs_norm_weil_height_bounds w) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def homogeneous_poly_or_size_bound (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ main_estimates_and_descent (e g) H ∧
        eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (radical_diophantine_approximation_height_bounds (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)

def homogeneous_poly_height_bound_height_bound_main_2 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N →
    main_estimates_and_descent g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
      aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ main_estimates_and_descent (e g) H ∧
          aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def pair_height_inequality_height_bound_main_2 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : bounded_height_framework.V.height_bound_specialization.pair_expansion_data P m k f) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    bounded_height_framework.V.algebraic_independence_bounding.pair_good_condition g P T → bounded_height_framework.V.algebraic_independence_bounding.construction_good_condition g 𝒞 → (∀ i, main_estimates_and_descent g (p i)) →
    (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), zero_preserving_map P.x y →
      bounded_algebraic_dependence (e g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.height_from_valuations y +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
            C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end multivariate_polynomial_homogeneous.height_bound_main

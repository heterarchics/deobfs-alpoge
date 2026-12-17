module
public import Proofs.constrained_solution_height
public import Proofs.auxiliary_height_bounds
public import Proofs.algebraic_independence_bounding
public import Proofs.algebraic_independence_bounding_2
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3

namespace absolute_value_height_bounds

open NumberField Height IsDedekindDomain Real Module MvPolynomial diophantine_approximation_height_bounds hensel_lift_transcendence bounded_height_framework.V.algebraic_independence_bounding

def aux_bound_base (E m : ℕ) : ℕ := (2 ^ (E + 1) + 1) ^ ((m + 1) ^ E)

def aux_bound_scaled (E m : ℕ) : ℕ := E * aux_bound_base E m ^ (E + 1)

def specialization_zero_set {F σ : Type} [Field F] (E : ℕ) (y : σ → F) : Set F :=
  {c | ∃ q : Polynomial (MvPolynomial σ ℤ), bounded_univariate_poly_of_mv E q ∧
    q.map (aeval y).toRingHom ≠ 0 ∧ (q.map (aeval y).toRingHom).eval c = 0}

def row_restriction {F : Type} {k n : ℕ} (p : Fin k → Fin n → F) (j : Fin k) :
    {l : Fin k × Fin n // l.1 < j} → F :=
  fun l => p l.1.1 l.1.2

def bound_formula_d_b (n d : ℕ) (H : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 * (2 ^ (d + 2) * exp (d * H)) ^ (d + 1)) ^ n

def iterated_derivation_apply_absolute_value_height_bounds {K : Type} [CommRing K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (α : Fin r → ℕ)
    (y : K) : K :=
  (List.finRange r).foldr (fun a z => (⇑(d a))^[α a] z) y

def derivation_log_derivative_absolute_value_height_bounds {K : Type} [Field K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (y : K) :
    List (Fin r) → K
  | [] => y
  | s :: w => d s (derivation_log_derivative_absolute_value_height_bounds d y w) / derivation_log_derivative_absolute_value_height_bounds d y w

def triangular_number_absolute_value_height_bounds (a : ℕ) : ℕ := a * a + a

def factorial_power_bound_absolute_value_height_bounds (n b : ℕ) : ℕ := (n + 1).factorial * 2 ^ (n * b + n + 1)

def height_spectrum_bound_property (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n κ : ℕ) (V : ℝ)
    (symmetric_positive_definite_imaginary : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ n → 1 ≤ V → indicator_weighted_abs_norm symmetric_positive_definite_imaginary ≤ κ * V →
      bounded_linear_annihilator (bounded_constrained_solution_set (n := n) symmetric_positive_definite_imaginary V κ)
        (G (n + κ + finrank ℚ F + (discr F).natAbs))

def all_growth_bounds_imply_main : Prop := ∀ G : ℕ → ℕ, height_spectrum_bound_property G → bounded_fiber_counting_property

def growth_bound_transfer_absolute_value_height_bounds : Prop :=
  ∀ G G' : ℕ → ℕ, level_relation 4 G G' → auxiliary_height_bound_multivariable G (shifted_bound_function_algebraic_independence_bounding G) → size_bound_class.entropy_admissibility G → Field.cramer_derivation_jacobian →
    Field.jacobian_determinant_nonvanishing → Field.field_jacobian_criterion → height_spectrum_bound_property G'

def specialization_finiteness_bound : Prop :=
  ∀ (F σ : Type) [Field F] [Fintype σ] (E : ℕ) (y : σ → F),
    (specialization_zero_set E y).Finite ∧ (specialization_zero_set E y).ncard ≤ aux_bound_scaled E (Fintype.card σ)

def schwarz_type_lemma : Prop :=
  ∀ (F : Type) [Field F] (n k E : ℕ) (T : Set (Fin n → F)), 1 ≤ n →
    ¬ bounded_linear_annihilator T (aux_bound_scaled E (k * n) ^ n) →
    ∃ p : Fin k → Fin n → F, (∀ j, p j ∈ T) ∧ ∀ (j : Fin k) (c : Fin n → F), c ≠ 0 →
      (∀ i, c i ∈ specialization_zero_set E (row_restriction p j)) → ∑ i, c i * p j i ≠ 0

def finiteness_implies_schwarz : Prop := specialization_finiteness_bound → schwarz_type_lemma

def height_finiteness_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | log_height_with_unit t ≤ H}.Finite ∧
      (({t : Fin n → F | log_height_with_unit t ≤ H}.ncard : ℕ) : ℝ) ≤ bound_formula_d_b n (finrank ℚ F) H

def derivation_wronskian_nonzero_criterion : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) →
    ∀ u : Fin n → K, (∀ c : Fin n → K, (∀ i a, d a (c i) = 0) → ∑ i, c i * u i = 0 → c = 0) →
      ∃ α : Fin n → Fin r → ℕ, (∀ l, ∑ a, α l a ≤ (l : ℕ)) ∧
        (Matrix.of fun l i => iterated_derivation_apply_absolute_value_height_bounds d (α l) (u i)).det ≠ 0

def iterated_derivation_polynomial_representation : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) → ∀ (α : Fin r → ℕ) (y : K),
      ∃ P : MvPolynomial (List (Fin r)) ℤ, main_estimates_and_descent (triangular_number_absolute_value_height_bounds (∑ a, α a)) P ∧
        (∀ w ∈ P.vars, 1 ≤ w.length ∧ w.length ≤ ∑ a, α a) ∧
          iterated_derivation_apply_absolute_value_height_bounds d α y = y * aeval (derivation_log_derivative_absolute_value_height_bounds d y) P

def height_bound_with_exceptional_set_absolute_value_height_bounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : Fin N → F)
    (symmetric_positive_definite_imaginary : Finset (HeightOneSpectrum (𝓞 F))) (L : Finset (Fin N)), (∀ l, y l ≠ 0) →
    (∀ l ∉ L, unit_outside_set symmetric_positive_definite_imaginary (y l)) →
      arithmetic_height_sum y ≤ indicator_weighted_abs_norm symmetric_positive_definite_imaginary + 2 * ∑ l ∈ L, logHeight₁ (y l) / finrank ℚ F

def solution_height_bound_absolute_value_height_bounds_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n b : ℕ) (κ : Type) [Fintype κ]
    (P : Fin n → Fin n → MvPolynomial κ ℤ), (∀ l i, main_estimates_and_descent b (P l i)) →
    ∀ (z : κ → F) (t : Fin n → F), (Matrix.of fun l i => aeval z (P l i)).det ≠ 0 →
      (∀ l, ∑ i, aeval z (P l i) * t i = if (l : ℕ) = 0 then 1 else 0) →
        log_height_with_unit t ≤ factorial_power_bound_absolute_value_height_bounds n b * (∑ c, logHeight₁ (z c) / finrank ℚ F + 1)

end absolute_value_height_bounds

end valuation_height_bounds_3

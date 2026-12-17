import Mathlib

section

namespace multivariate_polynomial_homogeneous.derivation_logarithmic_matrix

section Defs

variable {K : Type} [Field K] [CharZero K]

def derivation_stable_on_subfield (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x ∈ κ

def derivation_vanishes_on_subfield_derivation_logarithmic_matrix (κ : IntermediateField ℚ K) (d : Derivation ℚ K K) : Prop := ∀ x ∈ κ, d x = 0

noncomputable def determinant_ratio {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : K :=
  (Matrix.of fun i j => d j (u i) / u i).det

def independent_derivations_def (κ : IntermediateField ℚ K) {ι : Type} [DecidableEq ι] (D : ι → Derivation ℚ K K)
    (T : ι → K) : Prop :=
  (∀ i, derivation_vanishes_on_subfield_derivation_logarithmic_matrix κ (D i)) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

end Defs

end multivariate_polynomial_homogeneous.derivation_logarithmic_matrix

namespace bounded_height_framework.V.derivation_logarithmic_matrix

open multivariate_polynomial_homogeneous.derivation_logarithmic_matrix

def transcendence_basis_derivatives_exist : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
  (ι : Type) [DecidableEq ι] (T : ι → K), IsTranscendenceBasis κ T →
    ∃ D : ι → Derivation ℚ K K, independent_derivations_def κ D T

def derivation_vanishing_on_transcendence_basis : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
  (L : Type) [Field L] [CharZero L] [Algebra K L] (ι : Type) (T : ι → K), IsTranscendenceBasis κ T →
    ∀ d : Derivation ℚ K L, (∀ x ∈ κ, d x = 0) → (∀ i, d (T i) = 0) → d = 0

def non_integral_element_valuation_condition : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (s : ℕ) (T : Fin s → K), IsTranscendenceBasis κ T →
  ∀ ρ : K, ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ →
  ∃ (q : MvPolynomial (Fin s) κ) (v : Valuation K (WithZero (Multiplicative ℤ)))
    (R B : Subalgebra ℚ K) (e : Finset K),
    Prime q ∧ 1 < v ρ ∧ v (MvPolynomial.aeval T q) < 1 ∧
    (∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧
      x * MvPolynomial.aeval T b = MvPolynomial.aeval T a) ∧
    (∀ x, x ∈ B ↔ IsIntegral R x) ∧ (∀ x, x ∈ B ↔ x ∈ Submodule.span R (e : Set K)) ∧
    (∀ b ∈ B, v b ≤ 1) ∧ ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a

end bounded_height_framework.V.derivation_logarithmic_matrix

namespace multivariate_polynomial_homogeneous.derivation_logarithmic_matrix

def integral_ratio_of_derivatives : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K),
  (⊤ : IntermediateField κ K).FG → ∀ (c s : ℕ) (δ : Fin c → Derivation ℚ K K)
  (D : Fin s → Derivation ℚ K K), (∀ a, derivation_stable_on_subfield κ (δ a)) →
  (∀ E, derivation_vanishes_on_subfield_derivation_logarithmic_matrix κ E → E ∈ Submodule.span K (Set.range D)) →
  ∀ (ξ : Fin c ⊕ Fin s → K) (B₀ : Fin s → Fin c ⊕ Fin s), determinant_ratio D (ξ ∘ B₀) ≠ 0 →
  IsIntegral (Algebra.adjoin κ (Set.range fun B : Fin s → Fin c ⊕ Fin s =>
      determinant_ratio D (ξ ∘ B) / determinant_ratio D (ξ ∘ B₀)))
    (determinant_ratio (Sum.elim δ D) ξ / determinant_ratio D (ξ ∘ B₀))

def nonvanishing_jacobian_projection : Prop := ∀ (K : Type) [Field K] [CharZero K] (c s : ℕ)
  (δ : Fin c → Derivation ℚ K K) (D : Fin s → Derivation ℚ K K) (ξ : Fin c ⊕ Fin s → K),
  determinant_ratio (Sum.elim δ D) ξ ≠ 0 → ∃ B₀ : Fin s → Fin c ⊕ Fin s, determinant_ratio D (ξ ∘ B₀) ≠ 0

end multivariate_polynomial_homogeneous.derivation_logarithmic_matrix

end

module
public import Proofs.cross_ratio_height_forms
public import Proofs.bounded_log_height

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def finite_basis_extraction_height_conjectures_and_cross_ratio : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Set F), IntermediateField.adjoin ℚ S = ⊤ →
    ∃ T : Finset F, (T : Set F) ⊆ S ∧ T.card ≤ finrank ℚ F ∧ IntermediateField.adjoin ℚ (T : Set F) = ⊤

def nonvanishing_linear_combination_count : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (L : Finset (Fin n → K)), (∀ l ∈ L, l ≠ 0) → L.card ≤ N →
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ N) ∧ ∀ l ∈ L, ∑ i, (c i : K) * l i ≠ 0

def primitive_element_criterion_height_conjectures_and_cross_ratio_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (θ : F), (∀ σ τ : F →ₐ[ℚ] ℂ, σ θ = τ θ → σ = τ) →
    IntermediateField.adjoin ℚ {θ} = ⊤

def single_generator_combination : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : Finset F), IntermediateField.adjoin ℚ (T : Set F) = ⊤ →
    ∃ c : F → ℕ, (∀ t, c t ≤ finrank ℚ F ^ 2) ∧ IntermediateField.adjoin ℚ {∑ t ∈ T, (c t : F) * t} = ⊤

def single_generator_implication : Prop := nonvanishing_linear_combination_count → primitive_element_criterion_height_conjectures_and_cross_ratio_2 → single_generator_combination

def discriminant_lower_bound_height_conjectures_and_cross_ratio : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : F), IsIntegral ℤ α → IntermediateField.adjoin ℚ {α} = ⊤ →
    |(discr F : ℝ)| ≤ |((Algebra.discr ℚ (fun i : Fin (finrank ℚ F) => α ^ (i : ℕ)) : ℚ) : ℝ)|

def log_height_estimates : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : F),
    log |((Algebra.discr ℚ (fun i : Fin (finrank ℚ F) => α ^ (i : ℕ)) : ℚ) : ℝ)| ≤
      2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ α + (finrank ℚ F : ℝ) ^ 2 * log 2

def log_height_nat_bounds : Prop := finite_basis_extraction_height_conjectures_and_cross_ratio → single_generator_combination → discriminant_lower_bound_height_conjectures_and_cross_ratio → log_height_estimates → homogeneous_polynomials

end bounded_height_framework.height_conjectures_and_cross_ratio

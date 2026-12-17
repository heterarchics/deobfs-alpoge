module
public import Proofs.transcendence_wronskian_heights
public import Proofs.dual_derivations_transcendence

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.main_implication_framework
open Polynomial derivation_logarithmic_matrix

section Defs
variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M)

def valuation_condition_on_derivation (strict : Prop) (D : Derivation ℚ M M) (g : M) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

def derivation_extension_property_derivation_valuation_extension (K₀ K₁ : IntermediateField ℚ M) : Prop := ∀ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₁) →
  ∃ finite_subset_k0 : Finset M, (∀ g ∈ finite_subset_k0, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ finite_subset_k0, valuation_condition_on_derivation O strict D g) →
    ∃ D' : Derivation ℚ M M, (∀ x ∈ K₀, D' x = D x) ∧ ∀ g ∈ Ξ, valuation_condition_on_derivation O strict D' g
end Defs

def alg_hom_smoothness : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop)
  (D : Derivation ℚ M M) (f : M[X]) (x : M), f.eval x = 0 → x * f.derivative.eval x ≠ 0 →
  (∀ j, O.valuation (f.coeff j * x ^ j) ≤ O.valuation (x * f.derivative.eval x)) →
  (∀ i j, valuation_condition_on_derivation O strict D (f.coeff i / f.coeff j)) → valuation_condition_on_derivation O strict D x

def polynomial_coefficient_valuation_bound : Prop := ∀ (M : Type) [Field M] (O : ValuationSubring M) (x : M) (R : Multiset M),
  (∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)) → ∀ j,
    O.valuation (((X - C x) * (R.map fun y => X - C y).prod).coeff j * x ^ j) ≤
      O.valuation (x * (R.map fun y => x - y).prod)

def critical_point_valuation_existence_derivation_valuation_extension_2 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (x y₀ : M) (R : Multiset M), y₀ ∈ R → y₀ ≠ x →
  (∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y)) →
  ∃ a, (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval a = 0 ∧ O.valuation (x - a) = O.valuation (x - y₀)

def algebraic_element_valuation_transfer : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (K₀ : IntermediateField ℚ M) (x : M), IsAlgebraic K₀ x →
  ∃ finite_subset_k0 : Finset M, (∀ g ∈ finite_subset_k0, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ finite_subset_k0, valuation_condition_on_derivation O strict D g) →
    valuation_condition_on_derivation O strict D x

def adjoin_extension_from_alg_closed : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (K₀ : IntermediateField ℚ M),
  IsAlgClosed K₀ → ∀ x : M, derivation_extension_property_derivation_valuation_extension O K₀ (K₀ ⊔ IntermediateField.adjoin ℚ {x})

def full_extension_from_alg_closed : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ K₀ : IntermediateField ℚ M, derivation_extension_property_derivation_valuation_extension O K₀ ⊤

structure ultrametric_data (K : Type) [Field K] : Type 1 where
  F : Type
  [field : Field F]
  z : valuation_data_diophantine_approximation_framework_2 K F
  w : AbsoluteValue F ℝ
  μ : ℝ
  one_le : 1 ≤ μ
  add_le : ∀ a b, w (a + b) ≤ μ * max (w a) (w b)

attribute [instance] ultrametric_data.field

def ultrametric_data.size {K : Type} [Field K] (σ : ultrametric_data K) (g : K) : ℝ := σ.w (σ.z.val g)

def ultrametric_data.tendsto_cubic_bound {K : Type} [Field K] (σ : ultrametric_data K) (G S : Finset K) : Prop :=
  (∀ g ∈ G, g ∈ σ.z.A) ∧ ∀ c ∈ S, σ.size c ≤ σ.μ

def ultrafilter_valuation_subring_existence_derivation_valuation_extension_2 : Prop := ∀ (K : Type) [Field K] (ι : Type) (U : Ultrafilter ι) (σ : ι → ultrametric_data K),
  (∀ g, ∀ᶠ i in U, g ∈ (σ i).z.A) → ∃ O : ValuationSubring (AlgebraicClosure K), ∀ g : K,
    (algebraMap K _ g ∈ O ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n) ∧
    (O.valuation (algebraMap K _ g) < 1 ↔ ∀ n : ℕ, ∀ᶠ i in U, (σ i).μ ^ n * (σ i).size g < 1)

def dual_derivations_property {K ι : Type} [Field K] [CharZero K] [DecidableEq ι] (κ : IntermediateField ℚ K)
    (D : ι → Derivation ℚ K K) (ξ : ι → K) : Prop :=
  (∀ i, derivation_annihilated_by_dual κ (D i)) ∧ ∀ i j, D i (ξ j) / ξ j = if i = j then 1 else 0

def adjoin_with_base {K ι : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) (T : ι → K) : IntermediateField ℚ K :=
  κ ⊔ IntermediateField.adjoin ℚ (Set.range T)

def valuation_derivatives_existence_derivation_valuation_extension : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (t : ℕ)
  (D : Fin t → Derivation ℚ M M) (Ξ : Finset M) (τ₀ : Fin t → M), (∀ a, τ₀ a ∈ Ξ) → wronskian_determinant_diophantine_approximation_framework_2_2 D τ₀ ≠ 0 →
  ∃ (τ : Fin t → M) (D' : Fin t → Derivation ℚ M M), (∀ a, τ a ∈ Ξ) ∧ wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0 ∧
    (∀ a g, D' a g / g = wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ a g) / wronskian_determinant_diophantine_approximation_framework_2_2 D τ) ∧
    ∀ a, ∀ g ∈ Ξ, valuation_condition_on_derivation O (O.valuation (τ a) ≠ 1) (D' a) g

def transcendence_basis_size_bound : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s t : ℕ) (ξ : Fin s → K)
  (E : Fin s → Derivation ℚ K K) (T : Fin t → K), IsTranscendenceBasis κ ξ → dual_derivations_property κ E ξ → AlgebraicIndependent κ T →
  ∃ (𝒯 : Finset (Fin t → K)) (S G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoin_with_base κ T) ∧
    (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : ultrametric_data K, σ.tendsto_cubic_bound G S → ∃ τ ∈ 𝒯, ∃ B : Fin t → Fin s,
      1 ≤ σ.μ ^ n * σ.size (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B) τ) ∧
      (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) → 1 < σ.size (wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)

def derivation_ratio_size_bound : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → dual_derivations_to_transcendence_basis κ D T → ∀ U : Finset K,
  ∃ (𝒯 : Finset (Fin s → K)) (G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0 ∧ ∀ a, τ a ∈ adjoin_with_base κ T) ∧
    ∃ S : Finset K, (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : ultrametric_data K, σ.tendsto_cubic_bound G S → ∃ τ ∈ 𝒯, ∀ u ∈ U, ∀ a,
      σ.size (wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ a u) / wronskian_determinant_diophantine_approximation_framework_2_2 D τ) ≤ σ.μ ^ n ∧ (σ.μ = 1 → σ.size u = 1 → σ.size (τ a) ≠ 1 →
        σ.size (wronskian_determinant_diophantine_approximation_framework_2_2 D (Function.update τ a u) / wronskian_determinant_diophantine_approximation_framework_2_2 D τ) < 1)

def derivation_extension_to_algebraic_closure_derivation_valuation_extension_2 : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K),
  ∃ D' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K), ∀ g : K, D' (algebraMap K _ g) = algebraMap K _ (D g)

def main_implication_chain_1_derivation_valuation_extension : Prop := alg_hom_smoothness → polynomial_coefficient_valuation_bound → critical_point_valuation_existence_derivation_valuation_extension_2 → algebraic_element_valuation_transfer
def dual_derivations_implication : Prop := existence_dual_derivations → adjoin_extension_from_alg_closed
def main_implication_chain_3_derivation_valuation_extension : Prop := algebraic_element_valuation_transfer → adjoin_extension_from_alg_closed → full_extension_from_alg_closed
def main_implication_chain_4_derivation_valuation_extension : Prop :=
  existence_dual_derivations → derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → derivation_extension_to_algebraic_closure_derivation_valuation_extension_2 → ultrafilter_valuation_subring_existence_derivation_valuation_extension_2 → valuation_derivatives_existence_derivation_valuation_extension → full_extension_from_alg_closed → transcendence_basis_size_bound
def main_implication_chain_5_derivation_valuation_extension : Prop := derivation_extension_to_algebraic_closure_derivation_valuation_extension_2 → ultrafilter_valuation_subring_existence_derivation_valuation_extension_2 → valuation_derivatives_existence_derivation_valuation_extension → algebraic_element_valuation_transfer → derivation_ratio_size_bound

theorem main_theorem_derivation_valuation_extension (dual : existence_dual_derivations) (ext : derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) (simple : alg_hom_smoothness)
    (reduced_matrix_construction : polynomial_coefficient_valuation_bound) (of_target : critical_point_valuation_existence_derivation_valuation_extension_2) (limit : ultrafilter_valuation_subring_existence_derivation_valuation_extension_2) (lift : derivation_extension_to_algebraic_closure_derivation_valuation_extension_2) (uniform_valuation_bound_valuation_bound_construction : valuation_derivatives_existence_derivation_valuation_extension)
    (instance_construction_discriminant_height_main : main_implication_chain_1_derivation_valuation_extension) (step : dual_derivations_implication) (top : main_implication_chain_3_derivation_valuation_extension) (integral_operator : main_implication_chain_4_derivation_valuation_extension)
    (bound : main_implication_chain_5_derivation_valuation_extension) : transcendence_basis_size_bound ∧ derivation_ratio_size_bound :=
  ⟨integral_operator dual ext lift limit uniform_valuation_bound_valuation_bound_construction (top (instance_construction_discriminant_height_main simple reduced_matrix_construction of_target) (step dual)),
    bound lift limit uniform_valuation_bound_valuation_bound_construction (instance_construction_discriminant_height_main simple reduced_matrix_construction of_target)⟩

end bounded_height_framework.V.main_implication_framework

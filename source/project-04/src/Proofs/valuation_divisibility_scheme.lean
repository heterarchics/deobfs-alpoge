import Proofs.field_extension_decomposition

set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_axioms_and_properties
open IntermediateField GT
section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (D : Fin n → Derivation k K K) (μ : ValuationSubring K → ℕ)
def descent_data_frobenius_lifting (m : ℕ) (g : K) : Prop := ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) → ∀ π : O, Irreducible π →
  ∃ u : Fin n → O, O.valuation (g * π ^ (m - m ⌈/⌉ μ O)) ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m
def ratio_field_of_valuation_conditions (m : ℕ) : IntermediateField k K := adjoin k {a | ∃ g g', descent_data_frobenius_lifting D μ m g ∧ descent_data_frobenius_lifting D μ m g' ∧ a = g / g'}
end
def represents (p : ∀ (n : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K], (Fin n → Derivation k K K) → Prop) : Prop :=
  ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
    (⊤ : IntermediateField k K).FG → derivation_approximation_framework.algebraic_elements_in_bottom k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → p n k K D
def height_data_structure_ultrafilter_limit_independence : Prop := represents fun n _ K _ _ _ D => ∀ (μ : ValuationSubring K → ℕ) (T : Finset K), (∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) →
  (∃ l, Algebra.IsAlgebraic (ratio_field_of_valuation_conditions D μ l) K) → ∀ m ≥ 2 ^ 2 ^ (n + 12), ratio_field_of_valuation_conditions D μ m = ⊤
def algebraic_closure_property_valuation_divisibility_property_scheme : Prop := represents fun n k K _ _ _ D => transcendence_basis_derivation_property k K → ∀ m ≥ 2 ^ 2 ^ (n + 12), adjoin k {a | ∃ g g', integrality_condition_valuation_transcendence D m g ∧ integrality_condition_valuation_transcendence D m g' ∧ a = g / g'} = ⊤
def automorphism_count_bound_property : Prop := represents fun n k K _ _ _ D => IsAlgClosed k → transcendence_basis_derivation_property k K → ∀ v : ℝ,
  (∀ᶠ j : ℕ in Filter.atTop, (Module.finrank k (Submodule.span k {g | integrality_condition_valuation_transcendence D j g}) : ℝ) ≤ v * j ^ n) → Finite (K ≃ₐ[k] K) ∧ (Nat.card (K ≃ₐ[k] K) : ℝ) ≤ 2 ^ (n * 2 ^ (n + 13)) * v
end transcendence_main_conjectures.valuation_axioms_and_properties

import Proofs.transcendence_parametrization

namespace bounded_height_framework.transcendence_schanuel

open IntermediateField

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (D : Fin n → Derivation k K K)
  (μ : ValuationSubring K → ℕ)

def descent_data_frobenius_lifting (m : ℕ) (g : K) : Prop := ∀ O : ValuationSubring K, IsDiscreteValuationRing O →
  (∀ c : k, algebraMap k K c ∈ O) → ∀ π : O, Irreducible π → ∃ u : Fin n → O,
    O.valuation (g * π ^ (m - m ⌈/⌉ μ O)) ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m

def ratio_field_of_valuation_conditions (m : ℕ) : IntermediateField k K := adjoin k {a | ∃ g g', descent_data_frobenius_lifting D μ m g ∧ descent_data_frobenius_lifting D μ m g' ∧ a = g / g'}
end

def height_data_structure_ultrafilter_limit_independence (m₀ : ℕ → ℕ) : Prop := ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (z : Fin n → K) (D : Fin n → Derivation k K K), (⊤ : IntermediateField k K).FG →
  (∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) → IsTranscendenceBasis k z →
  (Matrix.of fun i j => D i (z j)) = 1 → ∀ (μ : ValuationSubring K → ℕ) (T : Finset K),
    (∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) → (∃ l, Algebra.IsAlgebraic (ratio_field_of_valuation_conditions D μ l) K) → ratio_field_of_valuation_conditions D μ (m₀ n) = ⊤

def minimal_degree_function_property : Prop := ∀ m₀, (∀ n, 0 < m₀ n) → height_data_structure_ultrafilter_limit_independence m₀ → step_finite_decomposition fun n => n * m₀ n

end bounded_height_framework.transcendence_schanuel

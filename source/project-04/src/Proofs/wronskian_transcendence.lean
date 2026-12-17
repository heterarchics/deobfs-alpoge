import Proofs.schanuel_height_dichotomy

namespace bounded_height_framework.algebraic_independence_derivations

open IntermediateField

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def det_wronskian_divisibility {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def transcendence_wronskian_condition : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ det_wronskian_divisibility D m g ∧ ∀ i, det_wronskian_divisibility D m (g * z i)

def algebraic_elements_in_adjoin (m₀ : ℕ → ℕ) : Prop := ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (z : Fin n → K) (D : Fin n → Derivation k K K), (∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) →
    transcendence_wronskian_condition k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
      adjoin k {a | ∃ g g', det_wronskian_divisibility D (m₀ n) g ∧ det_wronskian_divisibility D (m₀ n) g' ∧ a = g / g'} = ⊤

def minimal_degree_function_property : Prop := ∀ m₀, (∀ n, 0 < m₀ n) → algebraic_elements_in_adjoin m₀ → step_finite_decomposition fun n => n * m₀ n

end bounded_height_framework.algebraic_independence_derivations

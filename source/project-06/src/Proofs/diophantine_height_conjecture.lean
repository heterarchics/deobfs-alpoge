module
public import Proofs.bounded_finiteness_height

@[expose] public section

namespace diophantine_approximation_height_bounds

open NumberField Height Module

def height_bound_conjecture_diophantine_approximation_height_bounds : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.decomposition_property m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ (U : P.FinitelyGeneratedSubalgebra f) (c : ℝ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
        logHeight (fun i => φ ⟨P.x i, U.x_map_in_span_singleton i⟩) / d ≤
          c * P.height_from_valuations (fun i => φ ⟨P.x i, U.x_map_in_span_singleton i⟩) + C * (1 + Real.log |(discr F : ℝ)|)

end diophantine_approximation_height_bounds

module
public import Proofs.bounded_finiteness_height

@[expose] public section

namespace diophantine_approximation_height_bounds

open NumberField Module

def bounded_algebraic_points_finiteness : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.decomposition_property m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.FinitelyGeneratedSubalgebra f, ∀ (d : ℕ) (Δ B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → |(discr F : ℝ)| ≤ Δ →
      {φ : U.A →ₐ[ℚ] F | P.defect_sum (fun i => φ ⟨P.x i, U.x_map_in_span_singleton i⟩) ≤ B}.Finite ∧
      {φ : U.A →ₐ[ℚ] F | P.defect_sum (fun i => φ ⟨P.x i, U.x_map_in_span_singleton i⟩) ≤ B}.ncard ≤ k

end diophantine_approximation_height_bounds

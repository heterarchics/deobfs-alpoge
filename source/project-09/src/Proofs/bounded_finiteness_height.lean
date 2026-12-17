module
public import Proofs.diophantine_approx_bound_2

@[expose] public section

namespace diophantine_approximation_height_bounds

open NumberField

def bounded_finiteness_property_diophantine_approximation_height_bounds : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.decomposition_property m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.FinitelyGeneratedSubalgebra f, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
      {φ : U.A →ₐ[ℚ] F | P.height_from_valuations (fun i => φ ⟨P.x i, U.x_map_in_span_singleton i⟩) ≤ B}.Finite

end diophantine_approximation_height_bounds

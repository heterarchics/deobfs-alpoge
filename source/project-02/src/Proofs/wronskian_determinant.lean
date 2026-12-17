module
public import Proofs.gluing_data_height_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open MvPolynomial

def wronskian_determinant_schmidt_bunnell_jacobian {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {w_type : Type}
    {ρ : w_type → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data ρ) (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} {T : Finset ι} (v : T → ι → F) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : F :=
  (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (witt_index_inr_inr_inr_inl l)).det

end valuation_height_bounds_3.derivations_and_power_series_independence.schmidt_bunnell_jacobian

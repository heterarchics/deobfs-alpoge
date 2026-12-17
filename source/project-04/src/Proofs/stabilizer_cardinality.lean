module
public import Proofs.weierstrass_eisenstein_invariants

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem stabilizer_cardinality_invariant (g : SL(2, ℤ)) (τ : ℍ) :
    Nat.card {h : SL(2, ℤ) // h • (g • τ) = g • τ} = Nat.card {h : SL(2, ℤ) // h • τ = τ} :=
  Nat.card_congr
    { toFun := fun h => ⟨g⁻¹ * h.1 * g, by rw [mul_smul, mul_smul, h.2, inv_smul_smul]⟩
      invFun := fun h => ⟨g * h.1 * g⁻¹, by rw [mul_smul, mul_smul, inv_smul_smul, h.2]⟩
      left_inv := fun h => Subtype.ext (by simp [mul_assoc])
      right_inv := fun h => Subtype.ext (by simp [mul_assoc]) }

end valuation_height_bounds_4

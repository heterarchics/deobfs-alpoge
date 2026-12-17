module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_4

def weierstrass_torsion_det_relation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    ∀ e, full_p_torsion_embedding W p e → ∀ ζ : AlgebraicClosure F, IsPrimitiveRoot ζ p →
      ∀ σ (M : Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ v, galois_action_on_weierstrass_points W σ (e v) = e (M.mulVec v)) →
        σ ζ = ζ ^ M.det.val

end valuation_height_bounds_4

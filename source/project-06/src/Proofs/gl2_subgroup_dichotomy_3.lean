module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def dichotomy_gl2_subgroup : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))),
    (∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ G) ∨
    (¬ p ∣ Nat.card G ∧ (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60) ∨
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 ∧ ψ.trace = 0 ∧
      ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ =
        c • (ψ * (g : Matrix (Fin 2) (Fin 2) (ZMod p)))

end valuation_height_bounds_3

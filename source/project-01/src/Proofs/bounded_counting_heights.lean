import Proofs.canonical_height_annihilator
set_option autoImplicit false

namespace homogeneous_limit_heights

def choice_admissibility : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.callahan_height x.rep ≤ 1}.encard ≤ B

end homogeneous_limit_heights

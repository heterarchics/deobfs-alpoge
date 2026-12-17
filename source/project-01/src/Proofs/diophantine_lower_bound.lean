import Proofs.canonical_height_annihilator
set_option autoImplicit false

namespace canonical_height_and_annihilator_conjectures

def lower_bound_nonvanishing : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : rigid_polynomial_system K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.exterior_clifford_module_structure x → 1 ≤ (δ : ℝ) ^ (c * Module.finrank ℚ K ^ κ) * f.callahan_height x

end canonical_height_and_annihilator_conjectures

import Proofs.canonical_height_annihilator
set_option autoImplicit false

namespace canonical_height_and_annihilator_conjectures

def lower_bound_nonvanishing : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : homogeneous_triple_with_trivial_zero K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.extended_structure_with_deg_bound x → 1 ≤ (δ : ℝ) ^ (c * Module.finrank ℚ K ^ κ) * f.canonical_height_canonical_height_and_annihilator_conjectures x

end canonical_height_and_annihilator_conjectures

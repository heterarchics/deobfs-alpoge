import Proofs.canonical_height_annihilator
set_option autoImplicit false

namespace transcendence_bounded_freeness

def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | f.exterior_clifford_module_structure x.rep}.encard ≤ B

end transcendence_bounded_freeness

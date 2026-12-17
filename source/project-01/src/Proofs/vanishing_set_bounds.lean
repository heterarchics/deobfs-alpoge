import Proofs.canonical_height_annihilator
set_option autoImplicit false

namespace parametrization_bound_main_framework

def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | f.exterior_clifford_module_structure x.rep}.encard ≤ (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def choice_admissibility : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | (ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.callahan_height x.rep ≤ 1}.encard ≤
    (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def exp_dominance_condition : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ) (x : Fin (N + 1) → K), x ≠ 0 → ¬ f.exterior_clifford_module_structure x →
  1 < (ack 7 (N + δ + Module.finrank ℚ K) * δ ^ ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.callahan_height x

end parametrization_bound_main_framework

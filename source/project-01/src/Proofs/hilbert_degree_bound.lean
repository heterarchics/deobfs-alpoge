import Proofs.periodic_points_conjecture
import Proofs.canonical_height_annihilator
set_option autoImplicit false

namespace hilbert_function_degree_bounds
open MvPolynomial

def iterated_power_tower_bounded_height_finiteness : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iterated_power_tower_bounded_height_finiteness k x
def const (n : ℕ) : ℕ := iterated_power_tower_bounded_height_finiteness (iterated_power_tower_bounded_height_finiteness 99 n) 1
def finsupp_of_fin_function (N : ℕ) : ℕ := 2 ^ 2 ^ (21 * N + 200)

def bounded_torsion_cardinality : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ finsupp_of_fin_function N ∧
    ∀ x, x ≠ 0 → (const (N + δ) * Module.finrank ℚ K ^ finsupp_of_fin_function N : ℕ) * f.callahan_height x ≤ 1 → eval x G = 0
def periodic_point_annihilator_conjecture : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ finsupp_of_fin_function N ∧ ∀ x, x ≠ 0 → f.exterior_clifford_module_structure x → eval x G = 0
def lower_bound_nonvanishing : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : canonical_height_and_annihilator_conjectures.rigid_polynomial_system K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.exterior_clifford_module_structure x → 1 ≤ (δ : ℝ) ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250) * f.callahan_height x
def cardinality_bound_small_values : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.rigid_polynomial_system K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.equivariant_projection P.rep) →
    T.card ≤ const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250
def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.rigid_polynomial_system K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.exterior_clifford_module_structure P.rep) →
    T.card ≤ δ ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250)
def cross_ratio_and_torsion_bounds : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : height_chain_conjectures.rigid_polynomial_system K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.exterior_clifford_module_structure P.rep) →
    T.card ≤ iterated_power_tower_bounded_height_finiteness (iterated_power_tower_bounded_height_finiteness (250 * δ) 1) 1 * Module.finrank ℚ K ^ iterated_power_tower_bounded_height_finiteness (250 * δ) 1

end hilbert_function_degree_bounds

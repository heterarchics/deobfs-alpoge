import Mathlib
set_option autoImplicit false

namespace height_chain_conjectures
open MvPolynomial

structure rigid_polynomial_system (K : Type) [Field K] (δ : ℕ) where
  F : Fin 3 → MvPolynomial (Fin 3) K
  hom : ∀ i, (F i).IsHomogeneous δ
  lie_module_property : ∀ x : Fin 3 → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {δ : ℕ}
noncomputable def rigid_polynomial_system.H_det_one (f : rigid_polynomial_system K δ) (x : Fin 3 → K) : Fin 3 → K := fun i => eval x (f.F i)
def rigid_polynomial_system.exterior_clifford_module_structure (f : rigid_polynomial_system K δ) (x : Fin 3 → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.H_det_one^[n] x = c • f.H_det_one^[m] x
def rigid_polynomial_system.equivariant_projection (f : rigid_polynomial_system K δ) (x : Fin 3 → K) : Prop := ∃ (n : ℕ) (c : K), 0 < n ∧ f.H_det_one^[n] x = c • x

def bounded_degree_vanishing_polynomial_conjecture : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : rigid_polynomial_system K δ),
  ∃ (G : MvPolynomial (Fin 3) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.exterior_clifford_module_structure x → eval x G = 0
def cardinality_bound_small_values : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : rigid_polynomial_system K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.equivariant_projection P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ
def cross_ratio_and_torsion_bounds : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : rigid_polynomial_system K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.exterior_clifford_module_structure P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ

end height_chain_conjectures

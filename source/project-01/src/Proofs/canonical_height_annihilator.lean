import Mathlib
set_option autoImplicit false

namespace canonical_height_and_annihilator_conjectures
open MvPolynomial

structure rigid_polynomial_system (K : Type) [Field K] (N δ : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K
  hom : ∀ i, (F i).IsHomogeneous δ
  lie_module_property : ∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N δ : ℕ}
noncomputable def rigid_polynomial_system.H_det_one (f : rigid_polynomial_system K N δ) (x : Fin (N + 1) → K) : Fin (N + 1) → K := fun i => eval x (f.F i)
def rigid_polynomial_system.exterior_clifford_module_structure (f : rigid_polynomial_system K N δ) (x : Fin (N + 1) → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.H_det_one^[n] x = c • f.H_det_one^[m] x
noncomputable def rigid_polynomial_system.callahan_height [NumberField K] (f : rigid_polynomial_system K N δ) (x : Fin (N + 1) → K) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => Height.logHeight (f.H_det_one^[n] x) / (δ : ℝ) ^ n

def bounded_torsion_cardinality : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : rigid_polynomial_system K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → (c * Module.finrank ℚ K ^ κ : ℕ) * f.callahan_height x ≤ 1 → eval x G = 0
def periodic_point_annihilator_conjecture : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : rigid_polynomial_system K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.exterior_clifford_module_structure x → eval x G = 0

end canonical_height_and_annihilator_conjectures

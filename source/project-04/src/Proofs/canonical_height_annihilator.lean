import Mathlib
set_option autoImplicit false

namespace canonical_height_and_annihilator_conjectures
open MvPolynomial

structure homogeneous_triple_with_trivial_zero (K : Type) [Field K] (N δ : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K
  hom : ∀ i, (F i).IsHomogeneous δ
  lie_module_property : ∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N δ : ℕ}
noncomputable def homogeneous_triple_with_trivial_zero.base_tag_true (f : homogeneous_triple_with_trivial_zero K N δ) (x : Fin (N + 1) → K) : Fin (N + 1) → K := fun i => eval x (f.F i)
def homogeneous_triple_with_trivial_zero.extended_structure_with_deg_bound (f : homogeneous_triple_with_trivial_zero K N δ) (x : Fin (N + 1) → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.base_tag_true^[n] x = c • f.base_tag_true^[m] x
noncomputable def homogeneous_triple_with_trivial_zero.canonical_height_canonical_height_and_annihilator_conjectures [NumberField K] (f : homogeneous_triple_with_trivial_zero K N δ) (x : Fin (N + 1) → K) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => Height.logHeight (f.base_tag_true^[n] x) / (δ : ℝ) ^ n

def bounded_torsion_cardinality : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : homogeneous_triple_with_trivial_zero K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → (c * Module.finrank ℚ K ^ κ : ℕ) * f.canonical_height_canonical_height_and_annihilator_conjectures x ≤ 1 → eval x G = 0
def periodic_point_annihilator_conjecture : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : homogeneous_triple_with_trivial_zero K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.extended_structure_with_deg_bound x → eval x G = 0

end canonical_height_and_annihilator_conjectures

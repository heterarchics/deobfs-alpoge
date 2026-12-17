import Mathlib
set_option autoImplicit false

namespace height_chain_conjectures
open MvPolynomial

structure homogeneous_triple_with_trivial_zero (K : Type) [Field K] (δ : ℕ) where
  F : Fin 3 → MvPolynomial (Fin 3) K
  hom : ∀ i, (F i).IsHomogeneous δ
  lie_module_property : ∀ x : Fin 3 → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {δ : ℕ}
noncomputable def homogeneous_triple_with_trivial_zero.base_tag_true (f : homogeneous_triple_with_trivial_zero K δ) (x : Fin 3 → K) : Fin 3 → K := fun i => eval x (f.F i)
def homogeneous_triple_with_trivial_zero.extended_structure_with_deg_bound (f : homogeneous_triple_with_trivial_zero K δ) (x : Fin 3 → K) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ f.base_tag_true^[n] x = c • f.base_tag_true^[m] x
def homogeneous_triple_with_trivial_zero.approx_condition_B (f : homogeneous_triple_with_trivial_zero K δ) (x : Fin 3 → K) : Prop := ∃ (n : ℕ) (c : K), 0 < n ∧ f.base_tag_true^[n] x = c • x

def infinite_solution_extension_property : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : homogeneous_triple_with_trivial_zero K δ),
  ∃ (G : MvPolynomial (Fin 3) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ e ≤ c * Module.finrank ℚ K ^ κ ∧
    ∀ x, x ≠ 0 → f.extended_structure_with_deg_bound x → eval x G = 0
def cardinality_bound_small_values : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : homogeneous_triple_with_trivial_zero K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.approx_condition_B P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ
def cross_ratio_and_torsion_bounds : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : homogeneous_triple_with_trivial_zero K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.extended_structure_with_deg_bound P.rep) → T.card ≤ c * Module.finrank ℚ K ^ κ

end height_chain_conjectures

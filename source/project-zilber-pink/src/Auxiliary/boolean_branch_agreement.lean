module
public import Auxiliary.bounded_complexity_coords
public import Mathlib.Data.Nat.Nth

@[expose] public section

namespace sorting_network_permutation_bounds
open Finset cone_color_count
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α V P : Type} [Fintype V]
  {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {en : P → Bool → V} {n n' : P → ℕ}
  {g g' : (V → Λ → W) → E}

lemma prop_to_field_indicator_nonzero_implies_true {p : Prop} (h : (lift_equiv p : E) ≠ 0) : p := by
  simpa [lift_equiv] using h

def fast_growing_structure {k : ℕ} (en : P → Bool → V) (n : P → ℕ) (y : V → P × Fin k → W) : Prop :=
  ∀ p (j : Fin k), j < n p → y (en p false) (p, j) = y (en p true) (p, j)

end
end sorting_network_permutation_bounds

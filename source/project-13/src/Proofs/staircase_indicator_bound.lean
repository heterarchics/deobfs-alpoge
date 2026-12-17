module

public import Proofs.weighted_log_bound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

def indicator_at_index_measure_minkowski_constructions {n : ℕ} (o : Fin n) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if j = o then t else 0

def staircase_indicator {n : ℕ} (o : Fin n) (i : ℕ) (j : Fin n) : ℝ≥0 := if j = o then i else if j < o then 1 else 0

def lifted_indicator {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 := indicator_at_index_measure_minkowski_constructions (o p.1) (t p.1) p.2

namespace ultrafilter_growth_data
variable (R : ultrafilter_growth_data)

def choice_admissibility (Y : indexed_integer_family_abbrev) : Prop := ∀ ε > 0, R.equiv_structure Y fun i => Real.exp (ε * R.J i)

end ultrafilter_growth_data

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R)

def single_index_element (o : Fin R.n) (t : ℝ≥0) (Z : indexed_integer_family_abbrev) : W.X := W.K (fun _ : Unit => Z) fun p => indicator_at_index_measure_minkowski_constructions o t p.2

def ultrafilter_data : Prop := ∀ (u u' : ℕ → ℕ) (ξ index_map_x : ℝ≥0) (x z : W.X), (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R → (place_type_measure_minkowski_constructions.inf u').valid_encoding_structure_conditional_midpoint_protocol R →
  ξ * (place_type_measure_minkowski_constructions.inf u).depth R = index_map_x * (place_type_measure_minkowski_constructions.inf u').depth R →
  (place_type_measure_minkowski_constructions.inf u).depth R * W.eval_right_branch _ x (W.ν (.inf u) (ξ • z)) = (place_type_measure_minkowski_constructions.inf u').depth R * W.eval_right_branch _ x (W.ν (.inf u') (index_map_x • z))

def Top (𝔭 : place_type_measure_minkowski_constructions) (w : W.X) : Prop := ∀ x, W.eval_right_branch 𝔭 x (W.ν 𝔭 w) ≤ W.D x

def dense_subspace_structure (𝔭 : place_type_measure_minkowski_constructions) (w Θ : W.X) : Prop := ∀ x, W.eval_right_branch 𝔭 x (W.ν 𝔭 w) + inner_product_form x Θ ≤ W.eval_right_branch 𝔭 x (W.ν 𝔭 (w ⊞ Θ))

end cone_framework
end entropy_decomposition_determinant.measure_minkowski_constructions

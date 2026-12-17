module

public import Proofs.weighted_depth_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

def character_existence_on_fiber {n : ℕ} (o : Fin n) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if j = o then t else 0

def indicator_offset {n : ℕ} (o : Fin n) (i : ℕ) (j : Fin n) : ℝ≥0 :=
  if j = o then i else if j < o then 1 else 0

def indicator_offset_lift {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 :=
  character_existence_on_fiber (o p.1) (t p.1) p.2

namespace ultrafilter_growth_data
variable (R : ultrafilter_growth_data)

def choice_admissibility (Y : indexed_integer_family_abbrev) : Prop := ∀ ε > 0, R.morphism_structure Y fun i => Real.exp (ε * R.J i)

end ultrafilter_growth_data

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R)

def make_X_from_offset (o : Fin R.n) (t : ℝ≥0) (Z : indexed_integer_family_abbrev) : W.X :=
  W.K (fun _ : Unit => Z) fun p => character_existence_on_fiber o t p.2

def sieve_parameter_context : Prop := ∀ (u u' : ℕ → ℕ) (ξ index_map_2 : ℝ≥0) (x z : W.X), (transcendental_witness.inf u).base_change_data R → (transcendental_witness.inf u').base_change_data R →
  ξ * (transcendental_witness.inf u).depth R = index_map_2 * (transcendental_witness.inf u').depth R →
  (transcendental_witness.inf u).depth R * W.eval_right_branch _ x (W.ν (.inf u) (ξ • z)) =
    (transcendental_witness.inf u').depth R * W.eval_right_branch _ x (W.ν (.inf u') (index_map_2 • z))

def Top (𝔭 : transcendental_witness) (w : W.X) : Prop := ∀ x, W.eval_right_branch 𝔭 x (W.ν 𝔭 w) ≤ W.D x

def dense_subfield_structure_def (𝔭 : transcendental_witness) (w Θ : W.X) : Prop :=
  ∀ x, W.eval_right_branch 𝔭 x (W.ν 𝔭 w) + fin_sum_inclusion x Θ ≤ W.eval_right_branch 𝔭 x (W.ν 𝔭 (w ⊞ Θ))

end cone_framework
end entropy_decomposition_determinant.measure_minkowski_constructions

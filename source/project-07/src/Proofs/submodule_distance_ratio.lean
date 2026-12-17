import Proofs.tower_height_recursive_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula relative_rank_complement)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def normalized_submodule_index (x x' : boolean_formula (move_type ι V)) : ℝ :=
  ((Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (submodule_from_lattice p dep N y x') : ℝ) -
    Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (submodule_from_lattice p dep N y x ⊓ submodule_from_lattice p dep N y x' : Submodule _ _)) /
    Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N)
end

def spectrum_map_composition : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' x'' : boolean_formula (move_type ι V)),
  x.eval (zmod_to_submodule p dep N y) = (submodule_from_lattice p dep N y x).dualAnnihilator ∧
  height_data_distance p dep N y x x' = normalized_submodule_index p dep N y x x' ∧
  0 ≤ height_data_distance p dep N y x x' ∧ height_data_distance p dep N y x x' ≤ 1 ∧
  (submodule_from_lattice p dep N y x' ≤ submodule_from_lattice p dep N y x → height_data_distance p dep N y x x' = 0) ∧
  height_data_distance p dep N y x x'' ≤ height_data_distance p dep N y x x' + height_data_distance p dep N y x' x'' ∧
  height_data_distance p dep N y x (x' ⊓ x'') ≤ height_data_distance p dep N y x x' + height_data_distance p dep N y x x'' ∧
  height_data_distance p dep N y (x ⊔ x') x'' ≤ height_data_distance p dep N y x x'' + height_data_distance p dep N y x' x''

def dimension_ratio_bound : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (v : V) (θ : ℝ) (x' : boolean_formula (move_type ι V)) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep),
  ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y v)) F ≠ 0 → 0 < θ →
  (∀ G ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (θ * N), ∃ h : F * G ∈ filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N,
      (⟨F * G, h⟩ : filtration_submodule_graded_ideal_witt_constructions p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) ∈ submodule_from_lattice p dep N y x') →
  (Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (θ * N)) : ℝ) /
      Module.finrank (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (filtration_dual p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) ≤
    height_data_distance p dep N y (.atom (.t v Finset.univ θ)) x'

end bounded_height_framework.hilbert_nullstellensatz_core

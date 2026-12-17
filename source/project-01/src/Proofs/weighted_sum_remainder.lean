module

public import Proofs.tower_lift_interpolation

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def weighted_sum_of_functions (T : ∀ l : Λ, algebraic_cocycle_data D n η l) (a : Λ × Fin n → ℝ≥0) : reduction_structure_residue_map_module_structure W n := fun E =>
  box_finset_sum Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E
def default_weighted_sum (D : dense_data_structure W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : reduction_structure_residue_map_module_structure W n := digit_weighted_sum D n fun _ => 1 - ∑ l ∈ Λ, interval_indicator_probabilistic_independence_bounds_2 η l

end entropy_decomposition_determinant.probabilistic_independence_bounds

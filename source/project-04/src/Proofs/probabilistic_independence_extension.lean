module

public import Proofs.submodule_complement_valuation
public import Proofs.scaled_grid_lattice_bounds
import Proofs.weighted_sum_degree_bound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j}
theorem nonempty_extension_exists_probabilistic_independence_bounds (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) : Nonempty (valuation_lift_structure D η l G) := by
  obtain ⟨T⟩ := nonempty_ultraproduct_structure W.mass (chosen_scalar_action_map W j) (mf_truncation G) fun g => (eventually_G_d_matches h hG g).mono fun _ hd => hd.1
  obtain ⟨Z, hF, hH⟩ := (filtration_tag_submodule.holds_for_family T h hG).alg_closed_nonempty_root T.mass
  exact ⟨T, Z, hF, hH⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds

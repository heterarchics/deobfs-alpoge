module

public import Proofs.complement_valuation_shift
public import Proofs.scaled_grid_lattice_bound
import Proofs.root_multiplicity_submodule

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (ultrapower_existence)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}
theorem nonempty_extension_probabilistic_independence_bounds (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) : Nonempty (valuation_lift_structure D η l G) := by
  obtain ⟨T⟩ := ultrapower_existence (D.B even_embedding).val_eq_M_val _ _ fun g => (eventually_coincides_with_range_span h hG g).mono fun _ => And.left
  obtain ⟨Z, hF, hH⟩ := (filtration_tag_submodule.span_and_functional_constructions_are_independent T h hG).exists_zero_extension T.mass
  exact ⟨⟨T, Z, hF, hH⟩⟩
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds

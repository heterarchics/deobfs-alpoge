module
public import Proofs.convex_lift_tower_data
import Proofs.scalar_order_preservation
import Proofs.lift_indicator_smul

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller
open _root_.entropy_decomposition_determinant
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {η l η' l' : ℝ} [W.IsDense]

theorem l_function_monotone_under_subsets (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (h' : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η' l') (sub : holds_for_small_eta η' l' ⊆ holds_for_small_eta η l)
    (L : iterative_sequence_structure D η l) (L' : iterative_sequence_structure D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero => rw [L.zero, L'.zero]; exact fun _ _ _ => rfl
  | succ j ih =>
    exact product_mmf_pairing.le_G1 h h' (L.good j) (L'.good j) ih sub (L.good _) (L.step j) (L'.step j)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.module_map_teichmuller

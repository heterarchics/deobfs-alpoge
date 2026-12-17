module
public import Proofs.tower_lift_interpolation
import Proofs.bilinear_pairing_scaling
import Proofs.measure_lift_ordering

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {η l η' l' : ℝ} [W.IsDense]

theorem norm_add_le_of_le_padic_norm_bounds_and_embeddings (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') (sub : shift_join η' l' ⊆ shift_join η l) (L : step_finite_decomposition D η l)
    (L' : step_finite_decomposition D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero =>
    rw [L.zero, L'.zero]
    exact fun _ _ _ => rfl
  | succ j ih => exact product_mmf_pairing.step_right_continuous h h' (L.good j) (L'.good j) ih sub (L.good (j + 1)) (L.step j) (L'.step j)

end entropy_decomposition_determinant.module_map_teichmuller

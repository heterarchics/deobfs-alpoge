module
public import Proofs.moment_double_factorial
public import Proofs.mollifier_convolution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : saturation_set → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : saturation_set → σ → ZMod (p ^ n)}

theorem cone_shift_subtraction (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (θ : ℝ≥0) {E E' : saturation_set → ZMod (p ^ n)}
    (hE : proper_analytic_action_data (pair_height_add E E')) :
    probabilistic_independence_bounds.predicate_monotone_in_radius_v2 W θ (mollifier_function_construction S n a E ⊞₂ mollifier_function_construction S n c E') =
      mollifier_function_construction S n (fun i μ => a i μ - θ) E ⊞₂ mollifier_function_construction S n (fun i μ => c i μ - θ) E' := by
  cases n with
  | zero =>
    simp only [cone_shift_subtraction_properties.cone_sum_zero_at_zero, op_zero_right]
    exact cone_shift_subtraction_properties.cone_val_zero_cone_shift_subtraction_properties S θ
  | succ j => exact cone_shift_subtraction_properties.cone_val_shift_additive S ha hc θ hE

end additive_combinatorics_sieve.Cone

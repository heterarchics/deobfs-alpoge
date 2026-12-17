module
public import Proofs.cone_measure_moment
public import Proofs.convolution_shift_valuation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : product_finite_type → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : product_finite_type → σ → ZMod (p ^ n)}

theorem cone_shift_subtraction (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (θ : ℝ≥0) {E E' : product_finite_type → ZMod (p ^ n)}
    (hE : uniform_random_variable (shifted_pair E E')) :
    probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ (mollifier_function_construction S n a E ⊞₂ mollifier_function_construction S n c E') =
      mollifier_function_construction S n (fun i μ => a i μ - θ) E ⊞₂ mollifier_function_construction S n (fun i μ => c i μ - θ) E' := by
  cases n with
  | zero =>
    simp only [cone_shift_subtraction_properties.cone_sum_zero_at_zero, op_zero_right]
    exact cone_shift_subtraction_properties.cone_val_zero_cone_shift_subtraction_properties S θ
  | succ j => exact cone_shift_subtraction_properties.cone_val_shift_additive S ha hc θ hE

end additive_combinatorics_sieve.Cone

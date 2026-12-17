module
public import Proofs.iterate_average_gap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Proofs.analytic_order_decay_bounds

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.iterate_step_gap_bounds

theorem nonneg_iterate_step_gap_bounds (γ e : ℝ) (N i : ℕ) : 0 ≤ fold_list γ e N i :=
  relation_path_of_length.nonneg_iterate_step_gap_bounds γ e N i

theorem antitone_in_i {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (fold_list γ e N) :=
  relation_path_of_length.antitone_in_i he N

theorem step_bound_iterate_step_gap_bounds {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : fold_list γ e N i ≤ fold_list γ e N (i + 1) + max γ 0 :=
  relation_path_of_length.step_bound_iterate_step_gap_bounds he N i

theorem upper_bound_N4 {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : fold_list γ e N i ≤ N / 4 :=
  relation_path_of_length.upper_bound_N4 hγ he N i

theorem zero_gamma {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : fold_list γ e N = 0 :=
  relation_path_of_length.zero_gamma hγ he N

theorem measurable_in_gamma {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => fold_list (γ μ) e N i :=
  relation_path_of_length.measurable_in_gamma hγ e N i

theorem gamma_scaling_bounds_iterate_step_gap_bounds {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * fold_list 1 0 N i - e * N ≤ fold_list γ e N i ∧ fold_list γ e N i ≤ γ * fold_list 1 0 N i :=
  relation_path_of_length.gamma_scaling_bounds_iterate_step_gap_bounds hγ he N i

theorem consecutive_gap (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ fold_list 1 0 ((4 * j + 2) ^ 3) i - fold_list 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
  relation_path_of_length.consecutive_gap j hi

theorem gamma_lipschitz {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |fold_list γ e N i - fold_list γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| :=
  relation_path_of_length.gamma_lipschitz he N i

end additive_combinatorics_sieve.iterate_step_gap_bounds

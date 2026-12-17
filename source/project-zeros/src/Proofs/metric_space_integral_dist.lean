module

public import Proofs.lattice_step_integral
import Proofs.step_function_approximation
import Proofs.fatou_integral_convergence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
theorem self_distance_zero (x : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x x = 0 := step_function_convergence.self_distance_zero x
theorem symmetric_orthogonal_pair_lattice_steps_3 (x y : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x y = symmetric_distance_orthogonal_pair_lattice_steps y x := by
  simp only [symmetric_distance_orthogonal_pair_lattice_steps, add_comm]
theorem triangle_inequality_metric (x y z : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x z ≤ symmetric_distance_orthogonal_pair_lattice_steps x y + symmetric_distance_orthogonal_pair_lattice_steps y z :=
  step_function_convergence.triangle_inequality_metric x y z
theorem eq_of_dist_zero {x y : step_function_structure_entropy_decomposition_determinant L} (h : symmetric_distance_orthogonal_pair_lattice_steps x y = 0) : x = y := step_function_convergence.eq_of_dist_zero h
instance : MetricSpace (step_function_structure_entropy_decomposition_determinant L) where
  dist := symmetric_distance_orthogonal_pair_lattice_steps
  dist_self := self_distance_zero
  dist_comm := symmetric_orthogonal_pair_lattice_steps_3
  dist_triangle := triangle_inequality_metric
  eq_of_dist_eq_zero := eq_of_dist_zero
theorem dist_eq_integral_sqrt (x y : step_function_structure_entropy_decomposition_determinant L) :
    dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (cross_rel x y r + cross_rel y x r)) := rfl
theorem dist_squared_integral (x y : step_function_structure_entropy_decomposition_determinant L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂joint_step_measure x y := sq_eq_integral_diff_sq x y
theorem integral_step_distance_bound (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun a => valued_lattice.D1_lt_d (x.step a) (y.step a)) ∧
    ∫ a, valued_lattice.D1_lt_d (x.step a) (y.step a) ≤ √(top_val L) * dist x y :=
  ⟨step_function_convergence.integrable_step_distance x y, step_function_convergence.integral_step_distance_bound x y⟩
theorem dense_step_approximation_step_function_convergence (x : step_function_structure_entropy_decomposition_determinant L) {ε : ℝ} (hε : 0 < ε) : ∃ y : step_function_structure_entropy_decomposition_determinant L,
    (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε :=
  step_function_convergence.dense_step_approximation_step_function_convergence x hε
theorem finite_step_dense : Dense {x : step_function_structure_entropy_decomposition_determinant L | (Set.range x.step).Finite} := by
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨y, hy, -, hxy⟩ := dense_step_approximation_step_function_convergence x hε
  exact ⟨y, Metric.mem_ball'.2 hxy, hy⟩
theorem space_is_complete_orthogonal_pair_lattice_steps : CompleteSpace (step_function_structure_entropy_decomposition_determinant L) :=
  Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun _ => by positivity) fun u hu => by
      obtain ⟨y, hy⟩ := step_function_convergence.cauchy_convergence_exponential u hu
      exact ⟨y, tendsto_iff_dist_tendsto_zero.2 hy⟩
theorem subsequence_convergence_ae {x : ℕ → step_function_structure_entropy_decomposition_determinant L} {y : step_function_structure_entropy_decomposition_determinant L} (h : Tendsto x atTop (𝓝 y)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => valued_lattice.D1_lt_d ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  step_function_convergence.subsequence_convergence_ae (tendsto_iff_dist_tendsto_zero.1 h)
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant

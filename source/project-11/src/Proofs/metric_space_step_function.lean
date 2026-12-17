module

public import Proofs.lattice_step_integral_identity
import Proofs.clamped_step_approximation
import Proofs.fatou_step_convergence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
theorem distance_self_zero_step_function_convergence (x : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x x = 0 := step_function_convergence.distance_self_zero_step_function_convergence x
theorem dist_comm_orthogonal_pair_lattice_steps (x y : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x y = symmetric_distance_orthogonal_pair_lattice_steps y x := by simp only [symmetric_distance_orthogonal_pair_lattice_steps, add_comm]
theorem triangle_inequality_step_function_convergence (x y z : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x z ≤ symmetric_distance_orthogonal_pair_lattice_steps x y + symmetric_distance_orthogonal_pair_lattice_steps y z := step_function_convergence.triangle_inequality_step_function_convergence x y z
theorem eq_of_dist_zero {x y : step_function_structure_entropy_decomposition_determinant L} (h : symmetric_distance_orthogonal_pair_lattice_steps x y = 0) : x = y := step_function_convergence.eq_of_dist_zero h
instance : MetricSpace (step_function_structure_entropy_decomposition_determinant L) where
  dist := symmetric_distance_orthogonal_pair_lattice_steps
  dist_self := distance_self_zero_step_function_convergence
  dist_comm := dist_comm_orthogonal_pair_lattice_steps
  dist_triangle := triangle_inequality_step_function_convergence
  eq_of_dist_eq_zero := eq_of_dist_zero
theorem dist_integral_formula (x y : step_function_structure_entropy_decomposition_determinant L) : dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (cross_rel x y r + cross_rel y x r)) := rfl
theorem rep_distance_squared (x y : step_function_structure_entropy_decomposition_determinant L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂joint_step_measure x y := squared_distance_integral_identity x y
theorem integral_distance_bound (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun a => valued_lattice.join_meet_val_diff (x.step a) (y.step a)) ∧
    ∫ a, valued_lattice.join_meet_val_diff (x.step a) (y.step a) ≤ √(top_val L) * dist x y :=
  ⟨step_function_convergence.integrable_distance_step x y, step_function_convergence.integral_distance_bound x y⟩
theorem dense_finite_step_approximation (x : step_function_structure_entropy_decomposition_determinant L) {ε : ℝ} (hε : 0 < ε) : ∃ y : step_function_structure_entropy_decomposition_determinant L, (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε := step_function_convergence.dense_finite_step_approximation x hε
theorem dense_finite_step_range : Dense {x : step_function_structure_entropy_decomposition_determinant L | (Set.range x.step).Finite} := fun x =>
  Metric.mem_closure_iff.2 fun _ hε => (dense_finite_step_approximation x hε).imp fun _ h => ⟨h.1, h.2.2⟩
theorem complete_space_step_functions : CompleteSpace (step_function_structure_entropy_decomposition_determinant L) :=
  Metric.complete_of_convergent_controlled_sequences ((1 / 2) ^ ·) (fun _ => by positivity) fun u hu =>
    (step_function_convergence.cauchy_sequence_has_limit_step_function_convergence u hu).imp fun _ => tendsto_iff_dist_tendsto_zero.2
theorem convergence_subsequence_step_values {x : ℕ → step_function_structure_entropy_decomposition_determinant L} {y : step_function_structure_entropy_decomposition_determinant L} (h : Tendsto x atTop (𝓝 y)) : ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => valued_lattice.join_meet_val_diff ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  step_function_convergence.convergence_subsequence_step_values (tendsto_iff_dist_tendsto_zero.1 h)
end step_function_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant

import Proofs.witt_vector_frobenius_7

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework_2.algebraic_number_theory_minkowski

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def two_weight_function {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  (if x.2 = j then 1 else 0) + if (x.2 : ℕ) + 1 = j then 1 else 0

def matrix_row_swap {A : Type} (t : witt_vector_over_Zp p) (w : Matrix Bool A (witt_vector_over_Zp p)) : Matrix Bool A (witt_vector_over_Zp p) :=
  matrix_sum_elim_construction (fun _ : Unit => false) (fun _ => true) t w

end bounded_height_framework_2.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations

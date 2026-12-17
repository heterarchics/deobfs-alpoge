module

public import Proofs.step_function_operations
import Proofs.step_function_measure_convergence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]
theorem exists_product_measure_from_steps (x y : step_function_structure_entropy_decomposition_determinant L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Set.Ici a ×ˢ Set.Ici b) = val (x.step a ⊓ y.step b) :=
  step_function_convergence.exists_product_measure_from_steps x y
def joint_step_measure (x y : step_function_structure_entropy_decomposition_determinant L) : Measure (ℝ × ℝ) := (exists_product_measure_from_steps x y).choose
def measure_m_equals_opaque_constant (x : step_function_structure_entropy_decomposition_determinant L) : Measure ℝ := (joint_step_measure x x).map Prod.fst
def step_mean (x : step_function_structure_entropy_decomposition_determinant L) : ℝ := ∫ a, a ∂x.measure_m_equals_opaque_constant
def degree_integral_orthogonal_pair_lattice_steps (deg : L → ℝ) (x : step_function_structure_entropy_decomposition_determinant L) : ℝ :=
  (∫ a in Set.Ioi (0:ℝ), deg (x.step a)) + ∫ a in Set.Iic (0:ℝ), (deg (x.step a) - deg ⊤)
end step_function_structure_entropy_decomposition_determinant
def step_function_structure_entropy_decomposition_determinant.is_rat_of {L : Type*} [valued_complete_lattice L] (y : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L := y.translate_step (-y.step_mean)

end entropy_decomposition_determinant

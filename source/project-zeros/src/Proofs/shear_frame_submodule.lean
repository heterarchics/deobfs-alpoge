module

public import Proofs.shift_operator_invariants

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} [Fintype ι]
theorem shear_matrix_eq (a : K) : matrix_step_filtration_foundations.matrix_from_fin3 (a : OnePoint K) = !![1, -a; 0, 1] := rfl
theorem shear_matrix_det_one (a : K) : (matrix_step_filtration_foundations.matrix_from_fin3 (a : OnePoint K)).det ≠ 0 := by
  simp [shear_matrix_eq, Matrix.det_fin_two_of]
theorem shear_rows_pairwise_independent {k : ℕ} {c : Fin k → K} (h : Function.Injective c) : Pairwise fun v w =>
    matrix_step_filtration_foundations.matrix_from_fin3 (c v : OnePoint K) 0 0 * matrix_step_filtration_foundations.matrix_from_fin3 (c w : OnePoint K) 0 1 ≠
      matrix_step_filtration_foundations.matrix_from_fin3 (c v : OnePoint K) 0 1 * matrix_step_filtration_foundations.matrix_from_fin3 (c w : OnePoint K) 0 0 := fun v w hvw heq =>
  hvw (h (by simpa [shear_matrix_eq] using heq : c w = c v).symm)
theorem unit_submodule_norm_one (U : M.Sub Unit) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.of_submodule U : M.F) 1 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos _ (by norm_num),
    step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one _ (by norm_num)⟩
  have h0 : a ≤ 0 ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  have h1 : a ≤ 1 ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_value, h0, h1]
def build_frame_data_probabilistic_independence_bounds_3 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) :
    matrix_step_filtration_foundations.matrix_step_function_data_structure M k where
  g v := matrix_step_filtration_foundations.matrix_from_fin3 (c v : OnePoint K)
  det v := shear_matrix_det_one (c v)
  reduced_matrix_construction := shear_rows_pairwise_independent h
  z v := step_function_structure_entropy_decomposition_determinant.of_submodule (U v)
  R _ := 1
  int v := unit_submodule_norm_one (U v)
def step_submodule_probabilistic_independence_bounds_3 (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit :=
  z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def scaled_frame_vector_probabilistic_independence_bounds_3 (hM : M.top_val = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι)
    (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((build_frame_data_probabilistic_independence_bounds_3 (ν ∘ σ) h fun v => step_submodule_probabilistic_independence_bounds_3 ϑ r (z (σ v)) v).h hM).support_pair (s, 1)).translate_step (-(r * ϑ))
  else 0
open Classical in
def frame_squared_weight (hM : M.top_val = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) :
    ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((build_frame_data_probabilistic_independence_bounds_3 (ν ∘ σ) h fun v => step_submodule_probabilistic_independence_bounds_3 ϑ r (z (σ v)) v).h hM).sup_value
  else 0

end entropy_decomposition_determinant.probabilistic_independence_bounds

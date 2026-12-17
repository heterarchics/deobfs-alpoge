module

public import Proofs.shift_operator_invariants

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} [Fintype ι]
theorem shear_matrix_eq (a : K) : matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K) = !![1, -a; 0, 1] := rfl
theorem one_point_det_nonzero_probabilistic_independence_bounds (a : K) : (matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (a : OnePoint K)).det ≠ 0 := by
  simp [shear_matrix_eq, Matrix.det_fin_two_of]
theorem injective_pairwise_cross_product {k : ℕ} {c : Fin k → K} (h : Function.Injective c) : Pairwise fun v w =>
    matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (c v : OnePoint K) 0 0 * matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (c w : OnePoint K) 0 1 ≠
      matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (c v : OnePoint K) 0 1 * matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (c w : OnePoint K) 0 0 := fun v w hvw heq =>
  hvw (h (by simpa [shear_matrix_eq] using heq : c w = c v).symm)
theorem sub_unit_property (U : M.Sub Unit) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.lift_equiv U : M.F) 1 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.step_eq_top_when_a_nonpos _ (by norm_num),
    step_function_structure_entropy_decomposition_determinant.step_eq_bot_when_a_gt_one _ (by norm_num)⟩
  have h0 : a ≤ 0 ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  have h1 : a ≤ 1 ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_value, h0, h1]
def build_frame_data_probabilistic_independence_bounds_3 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) :
    matrix_step_filtration_foundations.matrix_step_function_data_structure M k where
  g v := matrix_step_filtration_foundations.one_point_matrix_matrix_step_filtration_foundations (c v : OnePoint K)
  det v := one_point_det_nonzero_probabilistic_independence_bounds (c v)
  reduced_matrix_construction := injective_pairwise_cross_product h
  z v := step_function_structure_entropy_decomposition_determinant.lift_equiv (U v)
  R _ := 1
  int v := sub_unit_property (U v)
def step_submodule_probabilistic_independence_bounds_3 (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit :=
  z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def scaled_frame_vector_probabilistic_independence_bounds_3 (hM : M.lift_sum_formula = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι)
    (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((build_frame_data_probabilistic_independence_bounds_3 (ν ∘ σ) h fun v => step_submodule_probabilistic_independence_bounds_3 ϑ r (z (σ v)) v).h hM).box_sum_over_finite_set (s, 1)).translate_step (-(r * ϑ))
  else 0
open Classical in
def frame_squared_weight (hM : M.lift_sum_formula = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) :
    ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((build_frame_data_probabilistic_independence_bounds_3 (ν ∘ σ) h fun v => step_submodule_probabilistic_independence_bounds_3 ϑ r (z (σ v)) v).h hM).digit_weighted_with_piecewise_gamma
  else 0

end entropy_decomposition_determinant.probabilistic_independence_bounds

module

public import Proofs.step_function_integrated_degree

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} [Fintype ι]

theorem shear_matrix_eq (a : K) : matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (a : OnePoint K) = !![1, -a; 0, 1] := rfl
theorem shear_matrix_det_nonzero (a : K) : (matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (a : OnePoint K)).det ≠ 0 := by simp [shear_matrix_eq]
theorem shear_matrix_cross_product_nonzero {k : ℕ} {c : Fin k → K} (h : Function.Injective c) : Pairwise fun v w =>
    matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (c v : OnePoint K) 0 0 * matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (c w : OnePoint K) 0 1 ≠
      matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (c v : OnePoint K) 0 1 * matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (c w : OnePoint K) 0 0 := fun v w hvw => by
  simpa [shear_matrix_eq] using (h.ne hvw).symm
theorem unit_sub_eval_eq_one (U : M.Sub Unit) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U : M.F) 1 := by
  refine ⟨fun a => ?_, step_function_structure_entropy_decomposition_determinant.scaling_step_eq_top_nonpos U (by norm_num), step_function_structure_entropy_decomposition_determinant.scaling_step_eq_bot_gt_one U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite, h₀, h₁]
def build_frame_data_probabilistic_independence_bounds_2 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) : matrix_step_filtration_foundations.matrix_step_function_data_structure M k where
  g v := matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (c v : OnePoint K)
  det v := shear_matrix_det_nonzero (c v)
  reduced_matrix_construction := shear_matrix_cross_product_nonzero h
  z v := step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U v)
  R _ := 1
  int v := unit_sub_eval_eq_one (U v)
def step_submodule_probabilistic_independence_bounds_2 (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit := z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def scaled_frame_vector_probabilistic_independence_bounds_2 (hM : M.top_val = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((build_frame_data_probabilistic_independence_bounds_2 (ν ∘ σ) h fun v => step_submodule_probabilistic_independence_bounds_2 ϑ r (z (σ v)) v).h hM).ef (s, 1)).is_unit_translation (-(r * ϑ))
  else 0
open Classical in
def scaled_frame_scalar (hM : M.top_val = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((build_frame_data_probabilistic_independence_bounds_2 (ν ∘ σ) h fun v => step_submodule_probabilistic_independence_bounds_2 ϑ r (z (σ v)) v).h hM).bound_sum_involving_T6
  else 0

end entropy_decomposition_determinant.probabilistic_independence_bounds

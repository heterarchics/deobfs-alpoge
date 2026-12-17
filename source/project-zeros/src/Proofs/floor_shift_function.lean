module

public import Proofs.submodule_dimension_delta

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def floor_shift_function (κ : ℝ) (b pair_relation_def : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊(x / κ + pair_relation_def + θ) / b⌋

theorem floor_shift_property {κ : ℝ} (hκ : 0 < κ) (b pair_relation_def : ℕ) (θ : ℝ) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure (floor_shift_function κ b pair_relation_def θ) := by
  refine ⟨fun x y hxy => ?_, ⟨1 / κ + pair_relation_def + |θ| + b, fun x => ?_⟩⟩
  · unfold floor_shift_function
    gcongr
  · unfold floor_shift_function
    set y : ℝ := x / κ + pair_relation_def + θ with hy
    have key : |(b : ℝ) * ⌊y / b⌋| ≤ |y| + b := by
      rcases Nat.eq_zero_or_pos b with h0 | hpos
      · simp [h0]
      · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
        have h1 : (b : ℝ) * ⌊y / b⌋ ≤ y := by
          have := Int.floor_le (y / b)
          calc (b : ℝ) * ⌊y / b⌋ ≤ b * (y / b) := by gcongr
            _ = y := by field_simp
        have h2 : y - b < (b : ℝ) * ⌊y / b⌋ := by
          have := Int.lt_floor_add_one (y / b)
          calc y - b = b * (y / b - 1) := by field_simp
            _ < b * ⌊y / b⌋ := by gcongr; linarith
        rw [abs_le]
        constructor <;> linarith [neg_abs_le y, le_abs_self y]
    have hyb : |y| ≤ |x| / κ + pair_relation_def + |θ| := by
      have h3 : |x / κ| = |x| / κ := by rw [abs_div, abs_of_pos hκ]
      calc |y| ≤ |x / κ + pair_relation_def| + |θ| := abs_add_le _ _
        _ ≤ |x / κ| + |(pair_relation_def : ℝ)| + |θ| := by gcongr; exact abs_add_le _ _
        _ = |x| / κ + pair_relation_def + |θ| := by rw [h3, abs_of_nonneg (by positivity : (0 : ℝ) ≤ pair_relation_def)]
    have h4 : 0 ≤ ((pair_relation_def : ℝ) + |θ| + b) * |x| := by positivity
    have h5 : |x| / κ = 1 / κ * |x| := by ring
    have reduction_coordinate_height_dichotomy : 0 ≤ 1 / κ := by positivity
    nlinarith [abs_nonneg x]

def evaluated_family_in_kernel (c : step_function_structure_matrix_step_filtration_foundations M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b pair_relation_def : ℕ) (θ : ℝ)
    (q : ℕ) : step_function_structure_entropy_decomposition_determinant (M.Sub (Fin q)) :=
  step_function_structure_entropy_decomposition_determinant.comp (floor_shift_function κ b pair_relation_def θ) (floor_shift_property hκ b pair_relation_def θ) (c.truncation_submodule g hg q)

def swap_sum_components (c : step_function_structure_matrix_step_filtration_foundations M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b pair_relation_def : ℕ) (θ : ℝ)
    (q : ℕ) : step_function_structure_entropy_decomposition_determinant (M.Sub (Fin q)) :=
  truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ evaluated_family_in_kernel c g hg hκ b pair_relation_def θ q

end spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds

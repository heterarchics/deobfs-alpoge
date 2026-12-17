module

public import Proofs.floor_shift_function

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.clipped_linear_map_construction

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def clipped_linear_map (κ : ℝ) (b pair_relation_def : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) / b⌋

theorem clipped_linear_map_nonneg (κ : ℝ) (b pair_relation_def : ℕ) (θ x : ℝ) : 0 ≤ clipped_linear_map κ b pair_relation_def θ x := by
  unfold clipped_linear_map
  have boolean_component_weight : 0 ≤ min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) := le_min (le_max_right _ _) (by positivity)
  have hf : (0 : ℤ) ≤ ⌊min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) / b⌋ :=
    Int.floor_nonneg.2 (div_nonneg boolean_component_weight (Nat.cast_nonneg _))
  have hf' : (0 : ℝ) ≤ (⌊min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) / b⌋ : ℝ) := by exact_mod_cast hf
  exact mul_nonneg (Nat.cast_nonneg _) hf'

theorem clipped_linear_map_le_two_w (κ : ℝ) (b pair_relation_def : ℕ) (θ x : ℝ) : clipped_linear_map κ b pair_relation_def θ x ≤ 2 * (pair_relation_def : ℝ) := by
  unfold clipped_linear_map
  have hv1 : min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) ≤ 2 * (pair_relation_def : ℝ) := min_le_right _ _
  rcases Nat.eq_zero_or_pos b with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
    have hfl := Int.floor_le (min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) / b)
    calc (b : ℝ) * ⌊min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) / b⌋
        ≤ b * (min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) / b) := by gcongr
      _ = min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) := by field_simp
      _ ≤ 2 * (pair_relation_def : ℝ) := hv1

theorem clipped_linear_map_is_valid {κ : ℝ} (hκ : 0 < κ) (b pair_relation_def : ℕ) (θ : ℝ) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure (clipped_linear_map κ b pair_relation_def θ) := by
  refine ⟨fun x y hxy => ?_, ⟨2 * (pair_relation_def : ℝ), fun x => ?_⟩⟩
  · have h1 : x / κ + pair_relation_def + θ ≤ y / κ + pair_relation_def + θ := by gcongr
    have h2 : min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) ≤ min (max (y / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) :=
      min_le_min_right _ (max_le_max_right _ h1)
    have h3 : min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) / b ≤
        min (max (y / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) / b :=
      div_le_div_of_nonneg_right h2 (Nat.cast_nonneg           _)
    have h4 := Int.floor_mono h3
    have h5 : (⌊min (max (x / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) / b⌋ : ℝ) ≤
        (⌊min (max (y / κ + pair_relation_def + θ) 0) (2 * (pair_relation_def : ℝ)) / b⌋ : ℝ) := by exact_mod_cast h4
    unfold clipped_linear_map
    exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg        _)
  · rw [abs_of_nonneg (clipped_linear_map_nonneg κ b pair_relation_def θ x)]
    have reduction_coordinate_height_dichotomy := clipped_linear_map_le_two_w κ b pair_relation_def θ x
    have h7 : (0 : ℝ) ≤ 2 * (pair_relation_def : ℝ) * |x| := by positivity
    nlinarith

def compose_with_clipped_linear (c : step_function_structure_matrix_step_filtration_foundations M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b pair_relation_def : ℕ) (θ : ℝ)
    (q : ℕ) : step_function_structure_entropy_decomposition_determinant (M.Sub (Fin q)) :=
  step_function_structure_entropy_decomposition_determinant.comp (clipped_linear_map κ b pair_relation_def θ) (clipped_linear_map_is_valid hκ b pair_relation_def θ) (c.truncation_submodule g hg q)

def add_zero_to_composed_map (c : step_function_structure_matrix_step_filtration_foundations M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b pair_relation_def : ℕ) (θ : ℝ)
    (q : ℕ) : step_function_structure_entropy_decomposition_determinant (M.Sub (Fin q)) :=
  truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ compose_with_clipped_linear c g hg hκ b pair_relation_def θ q

end spectral_character_approximation.arithmetic_geometry_heights.clipped_linear_map_construction

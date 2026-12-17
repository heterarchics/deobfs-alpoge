module
public import Proofs.floor_shift_function

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def mapped_submodule_with_step (q pair_relation_def k : ℕ) (A : M.Sub (Fin (2 * pair_relation_def))) : M.Sub (Fin q) :=
  A.map (poly_coeff_matrix_matrix_step_filtration_foundations ((X : K[X]) ^ k) (2 * pair_relation_def) q) ⊔ (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step ((k + 2 * pair_relation_def : ℕ) : ℝ)

end spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds.step_function_submodule_bounds

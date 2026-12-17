module
public import Proofs.submodule_step_truncation
public import Proofs.matrix_move_energy_bounds

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) {k : ℕ}

def matrix_dim (k b : ℕ) : ℕ := 2 * k * b

def cross_rel {h : masking_structure L} (E : h.matrix_family_structure k) (v : Fin k) : (𝓞 L)[X] := matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v) 0

def linear_polynomial_from_element {h : masking_structure L} (E : h.matrix_family_structure k) (v : Fin k) : (𝓞 L)[X] := matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map v) 1

def theta_element {h : masking_structure L} (E : h.matrix_family_structure k) : (𝓞 L)[X] := ∏ v, cross_rel E v

def homogeneous_eval_evaluation_subspace (F : (𝓞 L)[X]) (d : ℕ) (p : L × L) : L :=
  ∑ i ∈ Finset.range (d + 1), ((F.coeff i : 𝓞 L) : L) * p.1 ^ i * p.2 ^ (d - i)

def subspace_from_step_function {h : masking_structure L} (E : h.matrix_family_structure k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.matrix_from_poly_coeffs (E.g v) e) (matrix_step_filtration_foundations.singletons_iInf fun i : Fin e => (z v).step ((a : ℝ) - (i : ℝ)))

def evaluation_subspace (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin k × Fin (2 * b)) :=
  matrix_step_filtration_foundations.singletons_iInf fun p : Fin k × Fin (2 * b) => (z p.1).step ((b : ℝ) - (p.2 : ℝ))

def swap_limit {h : masking_structure L} (E : h.matrix_family_structure k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin (matrix_dim k b)) (𝓞 L) :=
  fun p j => (matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map p.1)⁻¹ 0 ^ (j : ℕ) * matrix_step_filtration_foundations.matrix_row_to_poly (E.parameterized_level_map p.1)⁻¹ 1 ^ (matrix_dim k b - 1 - j)).coeff p.2

def dual_matrix {h : masking_structure L} (E : h.matrix_family_structure k) (b : ℕ) : Matrix (Fin (matrix_dim k b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  fun r p => (cross_rel E p.1 ^ (p.2 : ℕ) * linear_polynomial_from_element E p.1 ^ (2 * b - 1 - p.2) *
    ∏ v' ∈ Finset.univ.erase p.1, cross_rel E v' ^ (2 * b)).coeff r

def power_product_matrix {h : masking_structure L} (E : h.matrix_family_structure k) (b : ℕ) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) (𝓞 L) :=
  fun r m => (theta_element E ^ ((matrix_dim k b - 1 - m) / k) * X ^ (m : ℕ)).coeff r

def combined_subspace (E : h.matrix_family_structure k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (matrix_dim k b)) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (toF (swap_limit E b)) (evaluation_subspace h z b)

def full_subspace (E : h.matrix_family_structure k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (matrix_dim k b)) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (toF (power_product_matrix E b)) (combined_subspace h E z b)

def subspace_measure_difference (E : h.matrix_family_structure k) (z : Fin k → h.W.M.F) (b : ℕ) : ℝ :=
  h.normalized_degree (full_subspace h E z b) - h.normalized_degree (evaluation_subspace h z b)

def apply_scalar_to_family (z : Fin k → h.W.M.F) (b : ℕ) : Fin k → h.W.M.F := fun v => (z v).is_rat_trunc (b : ℝ≥0)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

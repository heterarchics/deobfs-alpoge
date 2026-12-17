module
public import Proofs.sylvester_module_height
public import Proofs.coprime_norm_inequality
public import Proofs.truncated_bilinear_bounds

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace spectral_character_approximation.coprime_polynomial_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {F G : K[X]} {𝔟 : integral_element_structure M}

theorem coprime_eval_inequality (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (h_basis_le : 𝔟.bdd_above_condition) (s : OnePoint K) (z : M.F) :
    (boundary_weight_probabilistic_independence_bounds s (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G s) F G) : ℝ) * 𝔟.lipschitz_extension (matrix_from_fin3 (reduce_modulo_place F G s)) z ≤
      (generated_module_def F G (max_nat_degree F G) 𝔟).lipschitz_extension (matrix_from_fin3 s)
        ((boundary_weight_probabilistic_independence_bounds s (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G s) F G) : ℝ≥0) • z) := by
  exact coprime_norm_extension.coprime_norm_inequality
    (fun _ _ _ hFG hδ h_basis_le hψ z => truncated_bilinear_form_bounds.bilinear_form_scaling_inequality hFG hδ h_basis_le hψ z) hFG hδ h_basis_le s z

end spectral_character_approximation.coprime_polynomial_existence

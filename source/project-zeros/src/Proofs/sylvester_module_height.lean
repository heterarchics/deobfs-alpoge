module
public import Proofs.frobenius_gl_action_commutes
public import Proofs.admissible_valuation_limit
public import Proofs.weighted_local_contributions
public import Proofs.probabilistic_independence
public import Proofs.trunc_coeff_matrix

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace spectral_character_approximation.coprime_polynomial_existence
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

section subalgebra_extension_existence

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def sylvester_matrix_def (F G : K[X]) (δ n : ℕ) : Matrix (Fin (δ * (n - 1) + 1)) (Fin n) K :=
  fun k i => (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k

def sup_module_map_def (F G : K[X]) (δ : ℕ) (a : approximation_data_field_sieve_construction M) : approximation_data_field_sieve_construction M := fun e =>
  ⨆ (n : ℕ) (u : K[X]) (_ : u.natDegree + (δ * (n - 1) + 1) ≤ e),
    ((a n).map (sylvester_matrix_def F G δ n)).map (poly_coeff_matrix_matrix_step_filtration_foundations u (δ * (n - 1) + 1) e)

theorem sup_module_map_well_defined (F G : K[X]) (δ : ℕ) (a : approximation_data_field_sieve_construction M) : (sup_module_map_def F G δ a).is_stable_under_polynomials := by
  intro α β e
  simp only [sup_module_map_def, finite_strict_complete_distance.map_sup_commutes]
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
  have hu' : ((C α * X + C β) * u).natDegree + (δ * (n - 1) + 1) ≤ e + 1 := by
    have h1 : ((C α * X + C β) * u).natDegree ≤ (C α * X + C β).natDegree + u.natDegree :=
      natDegree_mul_le
    have h2 : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
    omega
  refine le_iSup_of_le n (le_iSup_of_le ((C α * X + C β) * u) (le_iSup_of_le hu' ?_))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matrix_step_filtration_foundations.linear_poly_trunc_eq, matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product _ hu]

def generated_module_def (F G : K[X]) (δ : ℕ) (𝔟 : integral_element_structure M) : integral_element_structure M := integral_element_structure.gen _ (sup_module_map_well_defined F G δ 𝔟.b)

end subalgebra_extension_existence

end spectral_character_approximation.coprime_polynomial_existence

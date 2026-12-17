module

public import Proofs.step_function_subunit

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

structure matrix_step_function_data_structure (M : finite_strict_complete_distance.{0} K) (k : ℕ) where
  g : Fin k → Matrix (Fin 2) (Fin 2) K
  det : ∀ v, (g v).det ≠ 0
  reduced_matrix_construction : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0
  z : Fin k → M.F
  R : Fin k → ℕ
  int : ∀ v, is_step_function_matrix_step_filtration_foundations (z v) (R v)

namespace matrix_step_function_data_structure
variable {k : ℕ} (D : matrix_step_function_data_structure M k)
def total_rank_sum : ℕ := ∑ v, D.R v
def integral_step_def (v : Fin k) (p : K × K) : K := D.g v 0 0 * p.1 + D.g v 0 1 * p.2
def twisted_all_steps_in_complement (p : K × K) : Prop := p ≠ 0 ∧ ∀ v, D.integral_step_def v p ≠ 0
def step_infimum_submodule (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (singletons_iInf fun j : Fin e => (D.z v).step (D.R v - j)).map (matrix_from_poly_coeffs (D.g v) e)
def shifted_supremum_submodule (e e' : ℕ) : M.Sub (Fin e') := ⨆ i : Fin (e' - e + 1), (D.step_infimum_submodule e).map (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ (i : ℕ)) e e')
def product_degree_multiplicative : K[X] := ∏ v, matrix_row_to_poly (D.g v) 0 ^ (2 * D.R v)
def full_convolution_bound (e : ℕ) : approximation_data_field_sieve_construction M := fun e' =>
  (D.shifted_supremum_submodule (min e (2 * D.total_rank_sum + 1)) (e' + 2 * D.total_rank_sum)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations D.product_degree_multiplicative e' (e' + 2 * D.total_rank_sum))
def density_x (e : ℕ) : ℝ := finite_strict_complete_distance.is_pow_of_succ (D.step_infimum_submodule e) - finite_strict_complete_distance.is_pow_of_succ (D.step_infimum_submodule (e - 1))
def top_index (a : ℝ) : ℕ := ((D.total_rank_sum : ℤ) - ⌈a⌉ + 1).toNat

def basis_defect_sum (𝔟 : integral_element_structure M) : ℝ := ∑ v, 𝔟.local_energy_density (D.g v) (D.z v) (D.R v) - 𝔟.sup_value
def divisibility_relation (c : step_function_structure_matrix_step_filtration_foundations M) : ℝ := ∑ v, c.local_energy_density (D.g v) (D.z v) (D.R v) - c.sup_value
end matrix_step_function_data_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant

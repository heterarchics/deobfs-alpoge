module

public import Proofs.step_function_energy_density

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
  union_translated_tiles : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0
  z : Fin k → M.F
  R : Fin k → ℕ
  int : ∀ v, is_step_function_matrix_step_filtration_foundations (z v) (R v)

namespace matrix_step_function_data_structure
variable {k : ℕ} (D : matrix_step_function_data_structure M k)
def total_rank_sum : ℕ := ∑ v, D.R v
def valuation_eventually_max (v : Fin k) (p : K × K) : K := D.g v 0 0 * p.1 + D.g v 0 1 * p.2
def twisted_all_steps_in_complement (p : K × K) : Prop := p ≠ 0 ∧ ∀ v, D.valuation_eventually_max v p ≠ 0
def atom_collection (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (singletons_iInf fun j : Fin e => (D.z v).step (D.R v - j)).map (matrix_to_companion_matrix (D.g v) e)
def depth_height_bound (e e' : ℕ) : M.Sub (Fin e') := ⨆ i : Fin (e' - e + 1), (D.atom_collection e).map (poly_shift_matrix (X ^ (i : ℕ)) e e')
def polynomial_product_over_places : K[X] := ∏ v, matrix_row_to_poly (D.g v) 0 ^ (2 * D.R v)
def bounded_submodule_family (e : ℕ) : good_tuple_structure_truncated_gauge_approximation M := fun e' =>
  (D.depth_height_bound (min e (2 * D.total_rank_sum + 1)) (e' + 2 * D.total_rank_sum)).reindex_T (poly_shift_matrix D.polynomial_product_over_places e' (e' + 2 * D.total_rank_sum))
def valuation_subring_ring_hom_quadratic_adjoin_valuation (e : ℕ) : ℝ := finite_strict_complete_distance.neg_log (D.atom_collection e) - finite_strict_complete_distance.neg_log (D.atom_collection (e - 1))
def top_index (a : ℝ) : ℕ := ((D.total_rank_sum : ℤ) - ⌈a⌉ + 1).toNat

def basis_defect_sum (𝔟 : integral_element_structure M) : ℝ := ∑ v, 𝔟.local_energy_density (D.g v) (D.z v) (D.R v) - 𝔟.sup_value
def filtered_ring_structure_witt_verschiebung_filtration (c : step_function_structure_matrix_step_filtration_foundations M) : ℝ := ∑ v, c.local_energy_density (D.g v) (D.z v) (D.R v) - c.sup_value
end matrix_step_function_data_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant

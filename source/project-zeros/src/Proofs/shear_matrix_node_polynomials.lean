module

public import Proofs.entropy_step_convolution
public import Proofs.matrix_map_submodule_elimination
public import Proofs.step_infimum_distance_metric
public import Proofs.step_function_subunit

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

def foldr_update (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -c; 0, 1]

structure labeled_edge_structure (A : matroid_structure_entropy_decomposition_determinant_3) (k : ℕ) where
  E : bounded_matrix_family A k
  node : Fin k → ℤ
  inj : Function.Injective node
  degree_shifted_eq : ∀ v, E.parameterized_level_map v = foldr_update (node v)
  pair_relation_def : ℕ
  h_pair_relation_def : 1 ≤ pair_relation_def
  r_formula_explicit_invariants : ∀ v, E.R v = pair_relation_def
  two_le : 2 ≤ k

namespace labeled_edge_structure

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def def_height_bounds_and_constructions_3 (a : ℕ) (w : Fin k) : ℤ × ℤ := ((a : ℤ) * F.node w + 1, a)

def u (a : ℕ) (w v : Fin k) : ℤ := (a : ℤ) * (F.node w - F.node v) + 1

def node_polynomial_product_step_function_and_node_energy (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (F.node w))

def node_separation_polynomial : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (F.node w))

def eval_polynomial_at_node (v : Fin k) : ℤ := (F.node_polynomial_product_step_function_and_node_energy v).eval (F.node v)

def fiber_weighted_sum (v : Fin k) : ℝ := Real.log |(F.eval_polynomial_at_node v : ℝ)|

def padic_log_weight (v : Fin k) (ℓ : Nat.Primes) : ℝ := padicValInt ℓ (F.eval_polynomial_at_node v) * Real.log ℓ

def S : A.M.Sub (Fin (2 * F.pair_relation_def) × Fin k) := matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun v => reverse_window_sequence (F.E.z v) F.pair_relation_def

def interpolation_matrix : Matrix (Fin (k * (2 * F.pair_relation_def))) (Fin (2 * F.pair_relation_def) × Fin k) ℤ :=
  Matrix.of fun n alg_hom_rename => ((Polynomial.X - Polynomial.C (F.node alg_hom_rename.2)) ^ (alg_hom_rename.1 : ℕ) * F.node_polynomial_product_step_function_and_node_energy alg_hom_rename.2 ^ (2 * F.pair_relation_def)).coeff n

def main_quantity : ℝ :=
  (1 - 1 / (k : ℝ)) * ∑ v, inner_product_form (F.E.z v) (F.E.mk_step_function_data.support_pair ((F.node v : ℚ), 1)) -
    (1 - 1 / (2 * k : ℝ)) * F.E.mk_step_function_data.cofinite_limit_distance F.E.mk_step_function_data + 1 / 2 * ∑ v, norm_from_origin (F.E.z v) ^ 2

def node_field_element (v : Fin k) : A.M.F := (F.E.z v).translate_step F.pair_relation_def

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights

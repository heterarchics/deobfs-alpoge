module

public import Proofs.shear_matrix_node_polynomials
public import Proofs.trunc_matrix_polynomial

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

section valuation_linear_combination_transcendence

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def multiples_up_to_bound (pair_relation_def b : ℕ) : Finset ℕ := (Finset.Icc 1 (2 * pair_relation_def / b)).image (· * b)

def submodule_from_matrix_and_basis (g : Matrix (Fin 2) (Fin 2) K) (pair_relation_def b : ℕ) (B : ℕ → integral_element_structure M) : M.Sub (Fin (2 * pair_relation_def)) :=
  ⨆ i ∈ multiples_up_to_bound pair_relation_def b, ((B i).truncation_submodule g i).map (poly_coeff_matrix_matrix_step_filtration_foundations ((Polynomial.X : K[X]) ^ (2 * pair_relation_def - i)) i (2 * pair_relation_def))

def dimension_difference (g : Matrix (Fin 2) (Fin 2) K) (pair_relation_def b : ℕ) (B : ℕ → integral_element_structure M) (z : M.F) : ℝ :=
  finite_strict_complete_distance.is_pow_of_succ (submodule_from_matrix_and_basis g pair_relation_def b B) - finite_strict_complete_distance.is_pow_of_succ (submodule_from_matrix_and_basis g pair_relation_def b B ⊓ reverse_window_sequence z pair_relation_def)

def weighted_sum_of_multiples (pair_relation_def b : ℕ) (B : ℕ → integral_element_structure M) : ℝ :=
  ∑ i ∈ multiples_up_to_bound pair_relation_def b, (B i).rank_in_subset * (2 * (i : ℝ) * b - (b : ℝ) ^ 2)

end valuation_linear_combination_transcendence

namespace labeled_edge_structure

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def submodule_for_index (b : ℕ) (B : ℕ → integral_element_structure A.M) (v : Fin k) : A.M.Sub (Fin (2 * F.pair_relation_def)) := submodule_from_matrix_and_basis (F.E.g v) F.pair_relation_def b B

def product_submodule_step_function_and_node_energy (b : ℕ) (B : ℕ → integral_element_structure A.M) : A.M.Sub (Fin (2 * F.pair_relation_def) × Fin k) := matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x (F.submodule_for_index b B)

def delta (b : ℕ) (B : ℕ → integral_element_structure A.M) (v : Fin k) : ℝ := dimension_difference (F.E.g v) F.pair_relation_def b B (F.E.z v)

def p_adic_weight_step_function_and_node_energy (ℓ : Nat.Primes) (v : Fin k) : ℝ := 2 * (2 * F.pair_relation_def : ℕ) * padicValInt ℓ (F.eval_polynomial_at_node v)

def binomial_matrix_step_function_and_node_energy (b e : ℕ) : Matrix (Fin b × Fin k) (Fin e) ℤ :=
  Matrix.of fun alg_hom_rename n => ((n : ℕ).choose (alg_hom_rename.1 : ℕ) : ℤ) * F.node alg_hom_rename.2 ^ ((n : ℕ) - alg_hom_rename.1)

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights

module

public import Proofs.shear_matrix_node_polynomials
public import Proofs.tor_height_integer_matrices

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace labeled_edge_structure

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def fin_cyclic_shift (c : Fin k) (n : ℕ) : Fin k :=
  ⟨(n + c) % k, Nat.mod_lt _ (by have := F.two_le; omega)⟩

def matrix_row_entry (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.pair_relation_def))) (Fin (2 * F.pair_relation_def) × Fin k) ℚ :=
  Matrix.of fun n alg_hom_rename => (-1 : ℚ) ^ ((n : ℕ) / k) * ((2 * F.pair_relation_def - alg_hom_rename.1 + ((n : ℕ) / k) - 1).choose (((n : ℕ) / k)) : ℚ) *
    (F.u a (F.fin_cyclic_shift c n) alg_hom_rename.2 : ℚ) ^ (-((2 * F.pair_relation_def - alg_hom_rename.1 + ((n : ℕ) / k) : ℕ) : ℤ))

def matrix_row_truncated (a : ℕ) (c : Fin k) (n : ℕ) : Matrix (Fin (k * (2 * F.pair_relation_def))) (Fin (2 * F.pair_relation_def) × Fin k) ℚ :=
  Matrix.of fun m alg_hom_rename => if (m : ℕ) < n then F.matrix_row_entry a c m alg_hom_rename else 0

def matrix_single_row (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.pair_relation_def))) : Matrix Unit (Fin (2 * F.pair_relation_def) × Fin k) ℚ :=
  Matrix.of fun _ alg_hom_rename => F.matrix_row_entry a c n alg_hom_rename

def submodule_from_truncated_matrix (a : ℕ) (c : Fin k) (n : ℕ) : A.M.Sub (Fin (2 * F.pair_relation_def) × Fin k) :=
  F.S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (F.matrix_row_truncated a c n) ⊥

def linear_constraints (a : ℕ) (c : Fin k) (m : ℕ) : ℚ[X] :=
  Polynomial.C (a : ℚ) * Polynomial.X - Polynomial.C ((a : ℚ) * F.node (F.fin_cyclic_shift c m) + 1)

def residual_half_max (a : ℕ) : Matrix (Fin (2 * F.pair_relation_def) × Fin k) (Fin (2 * F.pair_relation_def) × Fin k) ℚ :=
  diagonal fun alg_hom_rename => (a : ℚ) ^ (-((2 * F.pair_relation_def - alg_hom_rename.1 : ℕ) : ℤ))

def pair_from (a : ℕ) (w : Fin k) : ℚ × ℚ := (((F.def_height_bounds_and_constructions_3 a w).1 : ℚ), ((F.def_height_bounds_and_constructions_3 a w).2 : ℚ))

end labeled_edge_structure

end spectral_character_approximation.arithmetic_geometry_heights

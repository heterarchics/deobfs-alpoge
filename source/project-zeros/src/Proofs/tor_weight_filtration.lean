module

public import Proofs.entropy_degree_bounds
public import Proofs.height_sublattice_bounds
public import Proofs.matrix_map_submodule_elimination
public import Proofs.entropy_step_convolution

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {ι κ : Type} [Fintype ι] [Fintype κ]

def tor (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.entropy_adjusted_by_matrix S t - d.deg S + d.deg (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 t ⊥) + d.deg (S.map t : A.M.Sub κ)

variable [DecidableEq κ]

def truncated_submodule {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : ℕ) : A.M.Sub (Fin m × κ) :=
  G ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (Matrix.of fun p q : Fin m × κ => if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) ⊥

def single_column_matrix {m : ℕ} (j : Fin m) : Matrix κ (Fin m × κ) ℚ :=
  Matrix.of fun k q => if q = (j, k) then 1 else 0

def column_weight_sum {m : ℕ} (G : A.M.Sub (Fin m × κ)) : ℝ :=
  ∑ j : Fin m, d.entropy_adjusted_by_matrix (truncated_submodule G j) (single_column_matrix (κ := κ) j)

end spectral_character_approximation.arithmetic_geometry_heights

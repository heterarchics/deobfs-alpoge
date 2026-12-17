module

public import Proofs.linear_factor_splits
public import Proofs.resultant_ring_map
public import Proofs.cocycle_truncation

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant Polynomial

section Ring
variable {R : Type} [CommRing R]

def linear_poly_from_pair (p : R × R) : R[X] := C p.1 * X + C p.2

theorem linear_poly_nat_degree_le_one (p : R × R) : (linear_poly_from_pair p).natDegree ≤ 1 :=
  natDegree_linear_le

end Ring

section Field
variable {K : Type} [Field K]

def matrix_apply_to_pair (γ : Matrix (Fin 2) (Fin 2) K) (p : K × K) : K × K :=
  (p.1 * γ 0 0 + p.2 * γ 1 0, p.1 * γ 0 1 + p.2 * γ 1 1)

theorem matrix_det_one_additive_combinatorics_sieve (γ : Matrix (Fin 2) (Fin 2) K) : matrix_step_filtration_foundations.matrix_from_poly_coeffs γ 1 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [matrix_step_filtration_foundations.matrix_from_poly_coeffs]

end Field

end additive_combinatorics_sieve

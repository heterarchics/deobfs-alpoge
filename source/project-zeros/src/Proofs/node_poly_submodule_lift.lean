module

public import Proofs.tor_weight_filtration
public import Proofs.step_function_matrix_poly
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace pullback_submodule_and_distance_bounds

variable {k : ℕ} (node : Fin k → ℤ)

def node_polynomial : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (node w))

def sigma_plus_vertex (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (node w))

def taylor_coefficient_matrix (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun mv left_cancel_J_mul_Jprime =>
    (Polynomial.taylor (node mv.2) (Polynomial.X ^ (left_cancel_J_mul_Jprime.2 : ℕ) * node_polynomial node ^ (left_cancel_J_mul_Jprime.1 : ℕ))).coeff mv.1

def slice_function (f : ℤ[X]) (j : ℕ) : ℤ[X] := (f /ₘ node_polynomial node ^ j) %ₘ node_polynomial node

def polynomial_growth_closure (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun left_cancel_J_mul_Jprime mv =>
    (slice_function node ((Polynomial.X - Polynomial.C (node mv.2)) ^ (mv.1 : ℕ) * sigma_plus_vertex node mv.2 ^ (2 * b))
      left_cancel_J_mul_Jprime.1).coeff left_cancel_J_mul_Jprime.2

variable {A : matroid_structure_entropy_decomposition_determinant_3}

def sub_module_lift {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) : A.M.Sub (Fin (2 * b) × Fin k) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun v => matrix_step_filtration_foundations.singletons_iInf (U v)

def step_sub_module (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * b) × Fin k) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun v => matrix_step_filtration_foundations.singletons_iInf fun m : Fin (2 * b) => (z v).step ((b : ℝ) - m)

def pull (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : A.M.Sub (Fin (2 * b) × Fin k) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b)) V

def degree_drop (d : entropy_structure A) (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : ℝ :=
  d.deg V - d.deg (pull node b V)

end pullback_submodule_and_distance_bounds

end spectral_character_approximation.arithmetic_geometry_heights

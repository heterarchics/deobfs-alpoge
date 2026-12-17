import Mathlib

namespace matrix_quadratic_forms_2.solution_search_encoding

def auxiliary_bound_D_R_c (D R c : ℕ) : ℕ := c * D.factorial * (c * D * R ^ (2 * D) + 1) ^ D

def aux_func_large_bound (A : ℕ) : ℕ :=
  let N := (2 * A + 1) ^ (A + 1) * A
  let D := A ^ N
  let R := (N + 1) * (N * D ^ 2 + 1) ^ N * (A.factorial * (A + 1))
  D + (2 * R) ^ D + auxiliary_bound_D_R_c D R A.factorial

def dim_param_b_definition {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H : ℕ) : ℕ :=
  aux_func_large_bound (H + n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)

end matrix_quadratic_forms_2.solution_search_encoding

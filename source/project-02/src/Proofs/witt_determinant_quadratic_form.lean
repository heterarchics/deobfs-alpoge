import Proofs.theta_series_modular_deriv

namespace matrix_quadratic_forms

open Matrix Complex bounded_height_framework.gaussian_theta_transformations MvPolynomial

variable {g : ℕ}

abbrev matrix_vector_pair (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev doubled_state_space (g M : ℕ) : Type := derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M

abbrev extended_index_type_matrix_quadratic_forms_3 (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ upper_triangle_indices g

noncomputable def evaluation_map_matrix_quadratic_forms (M : ℕ) (P : matrix_vector_pair g) : doubled_state_space g M → ℂ :=
  Sum.elim (theta_series_zero_linear_term M P.1) (theta_series_shifted_gaussian_theta_transformations M P.1 P.2)

noncomputable def witt_vector_component (M : ℕ) (P : matrix_vector_pair g) (r : doubled_state_space g M) : extended_index_type_matrix_quadratic_forms_3 g → ℂ
  | .inl (.inl e) => if e = r.isRight then evaluation_map_matrix_quadratic_forms M P r else 0
  | .inl (.inr j) =>
    deriv (fun t : ℂ => evaluation_map_matrix_quadratic_forms M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p =>
    deriv (fun t : ℂ => evaluation_map_matrix_quadratic_forms M (P.1 + t • symmetric_single_entry_matrix p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def witt_determinant_matrix_quadratic_forms (M : ℕ) (f : Option (Fin g) →
    derivation_rank_kernel_structure g M) (P : matrix_vector_pair g) : ℂ :=
  (of fun s t : Option (Fin g) => witt_vector_component M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

end matrix_quadratic_forms

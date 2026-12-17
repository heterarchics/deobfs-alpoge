import Proofs.empty_module_27

namespace matrix_quadratic_forms_2

open Matrix Complex bounded_height_framework_2.gaussian_theta_transformations MvPolynomial

def algebraic_dependence_over_set {D ι : Type} (H : Set D) (x : D → ι → ℂ) (f : D → ℂ) : Prop :=
  ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧ ∀ d ∈ H, q.eval₂ (aeval (x d)).toRingHom (f d) = 0

variable {g : ℕ}

abbrev matrix_vector_pair (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev doubled_state_space (g M : ℕ) : Type := derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M

abbrev extended_index_type_matrix_quadratic_forms_3 (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ upper_triangle_indices g

noncomputable def evaluation_map_matrix_quadratic_forms (M : ℕ) (P : matrix_vector_pair g) : doubled_state_space g M → ℂ :=
  Sum.elim (theta_series_zero_linear_term M P.1) (theta_series_with_shift_gaussian_theta_transformations_3 M P.1 P.2)

noncomputable def derivative_coefficient_map (M : ℕ) (P : matrix_vector_pair g) (r : doubled_state_space g M) : extended_index_type_matrix_quadratic_forms_3 g → ℂ
  | .inl (.inl e) => if e = r.isRight then evaluation_map_matrix_quadratic_forms M P r else 0
  | .inl (.inr j) => deriv (fun t : ℂ => evaluation_map_matrix_quadratic_forms M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p => deriv (fun t : ℂ => evaluation_map_matrix_quadratic_forms M (P.1 + t • symmetric_single_entry_matrix p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def jacobian_determinant_matrix_quadratic_forms (M : ℕ) (f : extended_index_type_matrix_quadratic_forms_3 g → doubled_state_space g M) (P : matrix_vector_pair g) : ℂ :=
  (of fun s => derivative_coefficient_map M P (f s)).det

noncomputable def det_option_matrix (M : ℕ) (f : Option (Fin g) → derivation_rank_kernel_structure g M) (P : matrix_vector_pair g) : ℂ :=
  (of fun s t : Option (Fin g) => derivative_coefficient_map M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

def weighted_sum_condition (M k m : ℕ) (F : matrix_vector_pair g → ℂ) : Prop :=
  algebraic_dependence_over_set {d : matrix_vector_pair g × ℂˣ × ℂˣ | symmetric_positive_definite_complex_matrix d.1.1}
    (fun d r => (if r.isRight then d.2.2 else d.2.1 : ℂˣ) * evaluation_map_matrix_quadratic_forms M d.1 r) fun d => d.2.1 ^ k * d.2.2 ^ m * F d.1

def main_vanishing_property (g M : ℕ) : Prop :=
  (∀ f : extended_index_type_matrix_quadratic_forms_3 g → doubled_state_space g M, weighted_sum_condition M
    ((Finset.univ.filter fun i => ¬ (f i).isRight).card + 2 * (g + 2)) (Finset.univ.filter fun i => (f i).isRight).card
      (jacobian_determinant_matrix_quadratic_forms M f)) ∧
    (∀ f, weighted_sum_condition M 2 (g + 1) (det_option_matrix (g := g) M f)) ∧
    ∀ f : Frame g M, algebraic_dependence_over_set {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | symmetric_positive_definite_complex_matrix d.1}
      (fun d b => d.2 * theta_series_zero_linear_term M d.1 b) fun d => d.2 ^ dimension_formula_g g * extended_frame_determinant M d.1 f

def divisibility_vanishing_conjecture : Prop := ∀ g : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, 0 < M → N ∣ M → main_vanishing_property g M

end matrix_quadratic_forms_2

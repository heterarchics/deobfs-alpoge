import Proofs.jacobian_determinant_matrix
import Proofs.phase_weighted_frame_product
import Proofs.theta_series_summability

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework_2.gaussian_theta_transformations

variable {g M : ℕ}

def basis_expansion_function (e : Bool) (x : Fin g → ℂ) : extended_index_type_matrix_quadratic_forms_3 g → ℂ
  | .inl (.inl e') => if e' = e then 1 else 0
  | .inl (.inr j) => if e then x j else 0
  | .inr p => x p.1.1 * x p.1.2

noncomputable def theta_series_term_matrix_quadratic_forms (e : Bool) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (b : V (Fin g))
    (t : extended_index_type_matrix_quadratic_forms_3 g) : ℂ :=
  ∑' l, basis_expansion_function e (prepend_relation b l) t * (ex (2 * (prepend_relation b l ⬝ᵥ z)) * term Ω b l)

def block_matrix_determinant_condition_matrix_quadratic_forms (c : ℂ) (B : Matrix (extended_index_type_matrix_quadratic_forms_3 g) (extended_index_type_matrix_quadratic_forms_3 g) ℂ) : Prop :=
  ∃ X A Y Z, B = fromBlocks (fromBlocks 1 X 0 A) Y 0 Z ∧ A.det ^ 4 = c ^ 8 ∧ Z.det ^ 4 = c ^ (8 * (g + 1))

@[ext] structure isogeny_structure (g M : ℕ) where
  left : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M
  right : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M
  phase : doubled_state_space g M → ℂ
  left_surjective : Function.Surjective left
  right_surjective : Function.Surjective right
  root_of_unity_inner_product : ∀ r, phase r ^ (4 * M ^ 2) = 1
  orbit_intersect_set : ∀ χ, covering_condition_matrix_quadratic_forms_2 χ → covering_condition_matrix_quadratic_forms_2 (left ∘ χ)

namespace isogeny_structure

variable (s : isogeny_structure g M)

noncomputable def row_at_label (P : matrix_vector_pair g) (r : doubled_state_space g M) : extended_index_type_matrix_quadratic_forms_3 g → ℂ :=
  s.phase r • derivative_coefficient_map M P (r.map s.left s.right)

def related_by_block_matrix (c d : ℂ) (P Q : matrix_vector_pair g) : Prop := ∃ B, block_matrix_determinant_condition_matrix_quadratic_forms c B ∧
  ∀ r, derivative_coefficient_map M P r = (if r.isRight then d else c) • s.row_at_label Q r ᵥ* B

def perm_preserves_agreement_sets (P Q : matrix_vector_pair g) : Prop := ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ s.related_by_block_matrix c d P Q

def twist_surjectivity : Prop :=
  (∀ P, symmetric_positive_definite_imaginary P.1 → ∃ Q, symmetric_positive_definite_imaginary Q.1 ∧ s.perm_preserves_agreement_sets P Q) ∧ ∀ Q, symmetric_positive_definite_imaginary Q.1 → ∃ P, symmetric_positive_definite_imaginary P.1 ∧ s.perm_preserves_agreement_sets P Q

end isogeny_structure

noncomputable def real_part_with_imaginary_correction (P : matrix_vector_pair g) (x : Fin g → ℝ) : ℝ := imaginary_quadratic_form_matrix_quadratic_forms P.1 x + 2 * ∑ i, x i * (P.2 i).im

structure reduced_nonnegative_structure (M : ℕ) (P : matrix_vector_pair g) : Prop where
  reduced : hermite_reduction_conditions P.1
  re_bound : ∀ i, |(P.2 i).re| ≤ 1
  nonneg : ∀ l : Fin g → ℤ, 0 ≤ real_part_with_imaginary_correction P fun i => l i / M

structure bounded_below_structure (M R : ℕ) (P : matrix_vector_pair g) : Prop where
  imaginary_part_bound : imaginary_part_lower_bound_matrix_quadratic_forms (1 / R) P.1
  le : ∀ l : Fin g → ℤ, (∑ i, ((l i : ℝ) / M) ^ 2) / R - R ≤ real_part_with_imaginary_correction P fun i => l i / M

noncomputable def construct_lattice_from_symmetric_data (M : ℕ) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : matrix_vector_pair g :=
  (periodic_on M (ξ ∘ .inl) + diagonal fun i => M ^ 2 * ξ (.inr i), fun i => M ^ 2 * ξ (.inr i))

noncomputable def sym2_finsupp_zero_or_m_sq (g M : ℕ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun _ => M ^ 2)

end matrix_quadratic_forms_2

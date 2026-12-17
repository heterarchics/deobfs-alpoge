import Proofs.matrix_quadratic_forms_height
import Proofs.hermitian_form_bounds
import Proofs.polynomial_vanishing_bound
import Proofs.height_integer_relations

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix MvPolynomial

variable {L κ β : Type} [Field L] [NumberField L] (K : Type) [Field K] [NumberField K] [Algebra K L] {g : ℕ}

noncomputable def trace_form_definition (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[K] L) → β)) : K :=
  Algebra.trace K L (δ v.1 * ∏ s : L ≃ₐ[K] L, s (p (v.2 s)))

structure section_structure (L : Type) [Field L] [Algebra K L] (Ω : Matrix (Fin g) (Fin g) ℂ) (M N : ℕ) where
  form : (L ≃ₐ[K] L) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → V (Fin g) → ℂ
  isSection : ∀ s b, periodic_eigenform_structure M Ω (N ^ 2) (form s b)
  eval_poly_one : ∀ b a, form 1 b a = evaluation_2 N Ω ((N : ℝ) • a) b

variable {K} in
noncomputable def section_structure.trace {Ω : Matrix (Fin g) (Fin g) ℂ} {M N : ℕ} (D : section_structure K L Ω M N)
    (i : L →+* ℂ) (δ : κ → L) (v : κ × ((L ≃ₐ[K] L) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

structure section_data_structure (L : Type) [Field L] [Algebra K L] (g k N m : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  form : Fin m → V (Fin g) → ℂ
  z : ℕ → Fin m → K
  matrix : Matrix (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) (Fin m) L
  factor : ℂ
  symm_implies : symmetric_positive_definite_imaginary Ω
  ne_zero : k ≠ 0
  isSection : ∀ l, periodic_eigenform_structure (2 * k) Ω (N ^ 2) (form l)
  polarization_condition_dual_rational_subgroup : ∀ j, residue_pair_def (i.comp (algebraMap K L)) (z j) (form · (j • a))
  multivariate_polynomial_negative_sum_product : ∀ x b, evaluation_2 N Ω ((N : ℝ) • x) b = factor * ∑ l, i (matrix b l) * form l x
  dense : ∀ (Q : MvPolynomial (Fin m) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (form · (j • a)) Q = 0) →
    ∀ x, eval (form · x) Q = 0

def auxiliary_factorial_bound (g k N d : ℕ) : ℕ := (((4 * N ^ 2 * k) ^ (2 * g)).factorial * d * 16).factorial

def height_bound_computation (g N d H : ℕ) : ℕ :=
  let B := 3 ^ (H + d)
  vanishing_bound_threshold g N (1 + ((bounded_integer_lists_iterated ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum)

end matrix_quadratic_forms_2

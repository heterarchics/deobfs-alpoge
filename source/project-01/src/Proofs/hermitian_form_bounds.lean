import Proofs.theta_series_modular_space
import Proofs.height_quadratic_forms
import Proofs.tower_degree_vanishing
import Proofs.weighted_homogeneous_dual

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

section
variable {L κ β ι σ : Type} [Field L] [NumberField L] [Fintype κ]

open Classical in
structure dual_basis_integral_structure (c : ℕ) (δ ω : κ → L) : Prop where
  integral : ∀ j, IsIntegral ℤ (ω j)
  dual : ∀ j y, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ L (δ j * y) = z
  norm_le : ∀ (φ : L →+* ℂ) j, ‖φ (δ j)‖ ≤ c
  sum_eq : ∀ φ ψ : L →+* ℂ, ∑ j, φ (ω j) * ψ (δ j) = if φ = ψ then 1 else 0
  bounded : ∀ φ : L →+* ℂ, ∃ γ : κ → ℂ, (∀ j, ‖γ j‖ ≤ c) ∧
    ∀ ψ : L →+* ℂ, ∑ j, γ j * ψ (δ j) = if φ = ψ then 1 else 0

noncomputable def trace_product_def (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[ℚ] L) → β)) : ℚ :=
  Algebra.trace ℚ L (δ v.1 * ∏ s : L ≃ₐ[ℚ] L, s (p (v.2 s)))

def submatrix_det [Fintype σ] [DecidableEq σ] (T : Matrix ι σ ℂ) (I : σ → ι) : ℂ := (T.submatrix I id).det

variable {g k : ℕ}

noncomputable def wronskian_like_matrix (ψ : ι → V (Fin g) → ℂ) (a : V (Fin g)) : Matrix ι (Option (Fin g)) ℂ :=
  of fun l j => j.elim (ψ l a) fun n => deriv (fun s : ℝ => ψ l (a + s • (0, Pi.single n 1))) 0

structure shimura_data_matrix_quadratic_forms.hermitian_form_structure_matrix_quadratic_forms_2 (X : shimura_data_matrix_quadratic_forms g k ⊤) (N : ℕ) (i : L →+* ℂ) where
  form : (L ≃ₐ[ℚ] L) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → V (Fin g) → ℂ
  periodic_function_kernel_bound : ∀ s b, is_periodic_function_matrix_quadratic_forms X.Ω X.lattice (N ^ 2) (form s b)
  eval_poly_one : ∀ b a, form 1 b a = evaluation_2 N X.Ω ((N : ℝ) • a) b
  value : ∀ a : pair_of_rational_vectors (Fin g), (a : pair_of_rational_vectors (Fin g) ⧸ X.lattice) ∈ X.greedy_fix →
    ∃ p : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → L, ∀ s : L ≃ₐ[ℚ] L, residue_pair_def i (s ∘ p) fun b => form s b (replace_form a)

noncomputable def shimura_data_matrix_quadratic_forms.hermitian_form_structure_matrix_quadratic_forms_2.trace {X : shimura_data_matrix_quadratic_forms g k ⊤} {N : ℕ} {i : L →+* ℂ} (D : X.hermitian_form_structure_matrix_quadratic_forms_2 N i)
    (δ : κ → L) (v : κ × ((L ≃ₐ[ℚ] L) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

end

def degree_bound_formula_matrix_quadratic_forms_2 (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def factorial_bound_gkn (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def effective_bound_composition (e : ℕ → ℕ) (n r : ℕ) : ℕ := schmidt_evertse_ferretti_toolkit.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def polynomial_n_r_bound (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end matrix_quadratic_forms_2

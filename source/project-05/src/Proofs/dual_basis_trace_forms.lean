import Proofs.quadratic_form_lattice_matrix
import Proofs.schmidt_evertse_height_bound

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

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

def submatrix_determinant_matrix_quadratic_forms_2 [Fintype σ] [DecidableEq σ] (T : Matrix ι σ ℂ) (I : σ → ι) : ℂ := (T.submatrix I id).det

variable {g k : ℕ}

noncomputable def derivative_matrix (ψ : ι → phase_space_pair (Fin g) → ℂ) (a : phase_space_pair (Fin g)) :
    Matrix ι (Option (Fin g)) ℂ :=
  of fun l j => j.elim (ψ l a) fun n => deriv (fun s : ℝ => ψ l (a + s • (0, Pi.single n 1))) 0

structure abelian_scheme_data.hermitian_form_structure_matrix_quadratic_forms_3 (X : abelian_scheme_data g k ⊤) (N : ℕ) (i : L →+* ℂ) where
  form : (L ≃ₐ[ℚ] L) → pair_of_fin_functions (Fin g) N → phase_space_pair (Fin g) → ℂ
  scaled_kernel_condition : ∀ s b, is_modular_form_condition X.Ω X.lattice (N ^ 2) (form s b)
  eval_poly_one : ∀ b a, form 1 b a = lift_to_away_den N X.Ω ((N : ℝ) • a) b
  value : ∀ a : rational_pair_type (Fin g), (a : rational_pair_type (Fin g) ⧸ X.lattice) ∈ X.greedy_fix →
    ∃ p : pair_of_fin_functions (Fin g) N → L, ∀ s : L ≃ₐ[ℚ] L, lifts_to_algebra_hom i (s ∘ p) fun b =>
      form s b (cast_rat_to_real_pair a)

noncomputable def abelian_scheme_data.hermitian_form_structure_matrix_quadratic_forms_3.trace {X : abelian_scheme_data g k ⊤} {N : ℕ} {i : L →+* ℂ}
    (D : X.hermitian_form_structure_matrix_quadratic_forms_3 N i)
    (δ : κ → L) (v : κ × ((L ≃ₐ[ℚ] L) → pair_of_fin_functions (Fin g) N)) (a : phase_space_pair (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

end

end matrix_quadratic_forms

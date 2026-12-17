import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section

namespace complex_torus_lattice.P.analytic_set_structure
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma int_matrix_cast_mul {R : Type} [Ring R] (a b : Matrix ι ι ℤ) : integer_matrix_cocycle R (a * b) = integer_matrix_cocycle R a * integer_matrix_cocycle R b := by
  ext i k; simp [integer_matrix_cocycle, mul_apply]

lemma matrix_to_real_identity {R : Type} [Ring R] : integer_matrix_cocycle R (1 : Matrix ι ι ℤ) = 1 := by
  ext i k; by_cases h : i = k <;> simp [integer_matrix_cocycle, one_apply, h]

lemma matrix_vec_mul_div_commute (a : Matrix ι ι ℤ) (x : ι → ℝ) :
    (integer_matrix_cocycle ℂ a *ᵥ fun i => (x i : ℂ)) = fun i => ((integer_matrix_cocycle ℝ a *ᵥ x) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, integer_matrix_cocycle]

lemma complexification_commutes_with_integer_matvec (a : Matrix ι ι ℤ) (m : ι → ℤ) :
    (integer_matrix_cocycle ℂ a *ᵥ fun i => (m i : ℂ)) = fun i => ((a *ᵥ m) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, integer_matrix_cocycle]

lemma int_matrix_map_mul_gaussian_theta_transformations (a : Matrix ι ι ℤ) (b : Matrix ι ι ℝ) :
    (integer_matrix_cocycle ℝ a * b).map Complex.ofReal = integer_matrix_cocycle ℂ a * b.map Complex.ofReal := by
  ext i k; simp [integer_matrix_cocycle, mul_apply]

lemma real_matrix_mul_map_ofReal_matrix_complexification_lemmas (b : Matrix ι ι ℝ) (a : Matrix ι ι ℤ) :
    (b * integer_matrix_cocycle ℝ a).map Complex.ofReal = b.map Complex.ofReal * integer_matrix_cocycle ℂ a := by
  ext i k; simp [integer_matrix_cocycle, mul_apply]

lemma lift_bijective_x (γ : GL ι ℤ) : Function.Bijective fun x : ι → ℝ => integer_matrix_cocycle ℝ γ.1 *ᵥ x := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => integer_matrix_cocycle ℝ (γ⁻¹).1 *ᵥ x, fun x => ?_, fun x => ?_⟩
  · simp only [mulVec_mulVec, ← int_matrix_cast_mul, Units.inv_mul, matrix_to_real_identity, one_mulVec]
  · simp only [mulVec_mulVec, ← int_matrix_cast_mul, Units.mul_inv, matrix_to_real_identity, one_mulVec]

end complex_torus_lattice.P.analytic_set_structure

open complex_torus_lattice.P.analytic_set_structure Matrix in
theorem complex_torus_lattice.P.basis_repr_decomposition : complex_torus_lattice.axiom_height_growth_bound := by
  intro ι _ _ g Λ P j j₁ γ hB hc
  unfold complex_torus_lattice.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 at hB ⊢
  obtain ⟨hb, hl, hj⟩ := hB
  refine ⟨?_, fun z => ?_, ?_⟩
  · have e : (fun x : ι → ℝ => (P * complex_torus_lattice.integer_matrix_cocycle ℂ γ.1) *ᵥ fun i => (x i : ℂ)) =
        (fun x : ι → ℝ => P *ᵥ fun i => (x i : ℂ)) ∘ (fun x => complex_torus_lattice.integer_matrix_cocycle ℝ γ.1 *ᵥ x) := by
      funext x; simp only [Function.comp, ← mulVec_mulVec, matrix_vec_mul_div_commute]
    rw [e]; exact hb.comp (lift_bijective_x γ)
  · rw [hl z]; constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(γ⁻¹).1 *ᵥ m, ?_⟩
      rw [← mulVec_mulVec, complexification_commutes_with_integer_matvec, mulVec_mulVec, Units.mul_inv, one_mulVec]
    · rintro ⟨m, rfl⟩
      exact ⟨γ.1 *ᵥ m, by rw [← mulVec_mulVec, complexification_commutes_with_integer_matvec]⟩
  · rw [Matrix.mul_assoc, ← int_matrix_map_mul_gaussian_theta_transformations, hc, real_matrix_mul_map_ofReal_matrix_complexification_lemmas, ← Matrix.mul_assoc, hj, Matrix.smul_mul]

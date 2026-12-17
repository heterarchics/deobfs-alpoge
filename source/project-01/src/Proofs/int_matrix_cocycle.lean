import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.GoodValuationFamily
open Matrix
open matrix_quadratic_form_bounds (weight_data)

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem matrix_to_real_identity (R : Type) [Ring R] : integer_matrix_cocycle R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

theorem map_int_matrix_transpose (R : Type) [Ring R] (a : Matrix ι ι ℤ) : integer_matrix_cocycle R aᵀ = (integer_matrix_cocycle R a)ᵀ := by
  ext; simp

theorem map_gl_mul_inv (R : Type) [Ring R] (γ : GL ι ℤ) : integer_matrix_cocycle R γ.1 * integer_matrix_cocycle R γ⁻¹.1 = 1 := by
  rw [← int_matrix_cast_mul, Units.mul_inv, matrix_to_real_identity]

theorem map_gl_inv_mul (R : Type) [Ring R] (γ : GL ι ℤ) : integer_matrix_cocycle R γ⁻¹.1 * integer_matrix_cocycle R γ.1 = 1 := by
  rw [← int_matrix_cast_mul, Units.inv_mul, matrix_to_real_identity]

theorem map_gl_left_cancel (R : Type) [Ring R] (γ : GL ι ℤ) (X : Matrix ι ι R) : integer_matrix_cocycle R γ.1 * (integer_matrix_cocycle R γ⁻¹.1 * X) = X := by
  rw [← Matrix.mul_assoc, map_gl_mul_inv, Matrix.one_mul]

theorem map_gl_transpose_left_cancel (R : Type) [CommRing R] (γ : GL ι ℤ) (X : Matrix ι ι R) :
    (integer_matrix_cocycle R γ⁻¹.1)ᵀ * ((integer_matrix_cocycle R γ.1)ᵀ * X) = X := by
  rw [← Matrix.mul_assoc, ← transpose_mul, map_gl_mul_inv, transpose_one, Matrix.one_mul]

theorem inj (γ : GL ι ℤ) : Function.Injective (integer_matrix_cocycle ℝ γ.1).mulVec := fun x y h => by
  have := congrArg (integer_matrix_cocycle ℝ γ⁻¹.1).mulVec h
  simpa only [mulVec_mulVec, map_gl_inv_mul, one_mulVec] using this

def conjugate_representation (L : graded_system Γ ι) (γ : GL ι ℤ) : Γ →* Matrix ι ι modular_family_torsion where
  toFun s := integer_matrix_cocycle modular_family_torsion γ⁻¹.1 * L.ρ s * integer_matrix_cocycle modular_family_torsion γ.1
  map_one' := by simp only [map_one, Matrix.mul_one]; exact map_gl_inv_mul modular_family_torsion γ
  map_mul' s t := by
    simp only [map_mul, Matrix.mul_assoc, map_gl_left_cancel]

end complex_torus_lattice.P.GoodValuationFamily

open Matrix complex_torus_lattice.P.GoodValuationFamily in
theorem complex_torus_lattice.P.subgroup_map (positive_definite_lattice_reduction_holds : complex_torus_lattice.positive_definite_lattice_reduction) : complex_torus_lattice.torus_shift_covering := by
  intro Γ ι _ _ _ L χ every_mv_polynomial_is_bounded
  obtain ⟨E, hj, ⟨jacobian_nondegenerate, hpd⟩, hinv⟩ := every_mv_polynomial_is_bounded
  obtain ⟨γ, w, hw⟩ := positive_definite_lattice_reduction_holds ι (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) hpd
  have heq : (complex_torus_lattice.integer_matrix_cocycle ℝ γ⁻¹.1 * L.j * complex_torus_lattice.integer_matrix_cocycle ℝ γ.1)ᵀ * complex_torus_lattice.integer_matrix_cocycle ℝ (γ.1ᵀ * E * γ.1) =
      (complex_torus_lattice.integer_matrix_cocycle ℝ γ.1)ᵀ * (L.jᵀ * complex_torus_lattice.integer_matrix_cocycle ℝ E) * complex_torus_lattice.integer_matrix_cocycle ℝ γ.1 := by
    rw [complex_torus_lattice.int_matrix_cast_mul, complex_torus_lattice.int_matrix_cast_mul, map_int_matrix_transpose]
    simp only [transpose_mul, Matrix.mul_assoc, map_gl_transpose_left_cancel]
  refine ⟨γ, ⟨complex_torus_lattice.integer_matrix_cocycle ℝ γ⁻¹.1 * L.j * complex_torus_lattice.integer_matrix_cocycle ℝ γ.1, conjugate_representation L γ⟩, γ.1ᵀ * E * γ.1, w, ⟨?_, fun s _ => ?_⟩,
    ⟨?_, fun s _ => ?_⟩, ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩, ?_⟩
  · show complex_torus_lattice.integer_matrix_cocycle ℝ γ.1 * (complex_torus_lattice.integer_matrix_cocycle ℝ γ⁻¹.1 * L.j * complex_torus_lattice.integer_matrix_cocycle ℝ γ.1) = L.j * complex_torus_lattice.integer_matrix_cocycle ℝ γ.1
    simp only [Matrix.mul_assoc, map_gl_left_cancel]
  · show complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ.1 * (complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ⁻¹.1 * L.ρ s * complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ.1) = L.ρ s * complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ.1
    simp only [Matrix.mul_assoc, map_gl_left_cancel]
  · show complex_torus_lattice.integer_matrix_cocycle ℝ γ⁻¹.1 * L.j = complex_torus_lattice.integer_matrix_cocycle ℝ γ⁻¹.1 * L.j * complex_torus_lattice.integer_matrix_cocycle ℝ γ.1 * complex_torus_lattice.integer_matrix_cocycle ℝ γ⁻¹.1
    simp only [Matrix.mul_assoc, map_gl_mul_inv, Matrix.mul_one]
  · show complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ⁻¹.1 * L.ρ s = complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ⁻¹.1 * L.ρ s * complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ.1 * complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ⁻¹.1
    simp only [Matrix.mul_assoc, map_gl_mul_inv, Matrix.mul_one]
  · show complex_torus_lattice.integer_matrix_cocycle ℝ γ⁻¹.1 * L.j * complex_torus_lattice.integer_matrix_cocycle ℝ γ.1 * (complex_torus_lattice.integer_matrix_cocycle ℝ γ⁻¹.1 * L.j * complex_torus_lattice.integer_matrix_cocycle ℝ γ.1) = -1
    simp only [Matrix.mul_assoc, map_gl_left_cancel]
    rw [← Matrix.mul_assoc L.j L.j, hj, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, map_gl_inv_mul]
  · simp only [transpose_mul, transpose_transpose, jacobian_nondegenerate, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · show ((complex_torus_lattice.integer_matrix_cocycle ℝ γ⁻¹.1 * L.j * complex_torus_lattice.integer_matrix_cocycle ℝ γ.1)ᵀ * complex_torus_lattice.integer_matrix_cocycle ℝ (γ.1ᵀ * E * γ.1)).PosDef
    rw [heq]
    have h := hpd.conjTranspose_mul_mul_same (inj γ)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · show (complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ⁻¹.1 * L.ρ s * complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ.1)ᵀ * complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion (γ.1ᵀ * E * γ.1) *
        (complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ⁻¹.1 * L.ρ s * complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ.1) = χ s • complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion (γ.1ᵀ * E * γ.1)
    rw [complex_torus_lattice.int_matrix_cast_mul, complex_torus_lattice.int_matrix_cast_mul, map_int_matrix_transpose]
    simp only [transpose_mul, Matrix.mul_assoc, map_gl_transpose_left_cancel, map_gl_left_cancel]
    rw [show (L.ρ s)ᵀ * (complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion E * (L.ρ s * complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ.1)) =
      ((L.ρ s)ᵀ * complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion E * L.ρ s) * complex_torus_lattice.integer_matrix_cocycle complex_torus_lattice.modular_family_torsion γ.1 by simp only [Matrix.mul_assoc], hinv s]
    simp only [smul_mul_assoc, mul_smul_comm]
  · show matrix_quadratic_form_bounds.weight_data _ ((complex_torus_lattice.integer_matrix_cocycle ℝ γ⁻¹.1 * L.j * complex_torus_lattice.integer_matrix_cocycle ℝ γ.1)ᵀ * complex_torus_lattice.integer_matrix_cocycle ℝ (γ.1ᵀ * E * γ.1)) w
    rw [heq]
    exact hw

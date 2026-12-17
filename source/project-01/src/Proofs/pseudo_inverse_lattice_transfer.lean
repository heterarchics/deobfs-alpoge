import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.block_diagonal_submatrix_identities
open Matrix
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem map_integer_scalar_matrix {R : Type} [Ring R] (δ : ℕ) : integer_matrix_cocycle R (δ • (1 : Matrix ι ι ℤ)) = (δ : R) • 1 := by
  ext i j; simp only [integer_matrix_cocycle, map_apply, Matrix.smul_apply, one_apply]; split_ifs <;> simp

theorem map_gl_mul_inv (restricted_product_properties_main : restricted_product_properties) {m n : Type} {δ : ℕ} (hδ : 0 < δ) {A B : Matrix m n modular_family_torsion}
    (h : (δ : modular_family_torsion) • A = (δ : modular_family_torsion) • B) : A = B := by
  refine Matrix.ext fun i j => ?_
  have h1 : (δ : modular_family_torsion) * A i j = δ * B i j := congrFun (congrFun h i) j
  refine sub_eq_zero.1 (restricted_product_properties_main.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [zsmul_eq_mul, Int.cast_natCast, mul_sub, h1, sub_self]

theorem independent_family_Z {δ : ℕ} (hc : card κ = card ι) (hδ : 0 < δ) {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ}
    (h : T' * T = δ • 1) : T * T' = δ • 1 := by
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hq : ((δ : ℚ)⁻¹ • integer_matrix_cocycle ℚ T') * integer_matrix_cocycle ℚ T = 1 := by
    rw [Matrix.smul_mul, ← int_matrix_cast_mul, h, map_integer_scalar_matrix, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have h2 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc.symm)).2 hq
  rw [Matrix.mul_smul, ← int_matrix_cast_mul] at h2
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  change integer_matrix_cocycle ℚ (T * T') = integer_matrix_cocycle ℚ (δ • 1)
  rw [map_integer_scalar_matrix]
  calc integer_matrix_cocycle ℚ (T * T') = (δ : ℚ) • ((δ : ℚ)⁻¹ • integer_matrix_cocycle ℚ (T * T')) := by
        rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
    _ = (δ : ℚ) • 1 := by rw [h2]

theorem move {R : Type} [CommRing R] {δ : ℕ} {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ} (h1 : T' * T = δ • 1)
    (h2 : T * T' = δ • 1) {A : Matrix ι ι R} {B : Matrix κ κ R} (h : integer_matrix_cocycle R T * B = A * integer_matrix_cocycle R T) :
    (δ : R) • (B * integer_matrix_cocycle R T') = (δ : R) • (integer_matrix_cocycle R T' * A) := by
  calc (δ : R) • (B * integer_matrix_cocycle R T') = integer_matrix_cocycle R (T' * T) * B * integer_matrix_cocycle R T' := by
        rw [h1, map_integer_scalar_matrix]; simp only [Matrix.smul_mul, Matrix.one_mul]
    _ = integer_matrix_cocycle R T' * A * integer_matrix_cocycle R (T * T') := by
        rw [int_matrix_cast_mul, int_matrix_cast_mul, Matrix.mul_assoc (integer_matrix_cocycle R T'), h]; simp only [Matrix.mul_assoc]
    _ = (δ : R) • (integer_matrix_cocycle R T' * A) := by rw [h2, map_integer_scalar_matrix, Matrix.mul_smul, Matrix.mul_one]

theorem gl_element_in_hom (restricted_product_properties_main : restricted_product_properties) (k : field_structure_def) (L : graded_system (lie_algebra_slice_axioms_bundle k) ι) (L' : graded_system (lie_algebra_slice_axioms_bundle k) κ) (hi : isometry_condition_complex_torus_lattice L' L) (hm : nested_sum_type_x k L) :
    nested_sum_type_x k L' := by
  obtain ⟨hc, T, hT, δ, hδ, T', hT'⟩ := hi
  have iterated_tower_bounds_3 : integer_matrix_cocycle ℝ T * L'.j = L.j * integer_matrix_cocycle ℝ T ∧
      ∀ s ∈ (⊤ : Subgroup (lie_algebra_slice_axioms_bundle k)), integer_matrix_cocycle modular_family_torsion T * L'.ρ s = L.ρ s * integer_matrix_cocycle modular_family_torsion T := hT
  have h_indep_family := independent_family_Z hc hδ hT'
  have hj' : integer_matrix_cocycle ℝ T' * L.j = L'.j * integer_matrix_cocycle ℝ T' :=
    ((smul_right_injective _ (by exact_mod_cast hδ.ne' : (δ : ℝ) ≠ 0)) (move hT' h_indep_family iterated_tower_bounds_3.1)).symm
  have h_one_le_rho : ∀ s, integer_matrix_cocycle modular_family_torsion T' * L.ρ s = L'.ρ s * integer_matrix_cocycle modular_family_torsion T' := fun s =>
    (map_gl_mul_inv restricted_product_properties_main hδ (move hT' h_indep_family (iterated_tower_bounds_3.2 s (Subgroup.mem_top s)))).symm
  obtain ⟨h, τ, E, φ, hh, hs, hE, left_kernel_of_one_minus_eps, hj, hρ⟩ := hm
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have e2 : integer_matrix_cocycle ℚ T * integer_matrix_cocycle ℚ T' = (δ : ℚ) • 1 := by rw [← int_matrix_cast_mul, h_indep_family, map_integer_scalar_matrix]
  refine ⟨h, τ, ((δ : ℚ) ^ 2)⁻¹ • ((integer_matrix_cocycle ℚ T)ᵀ * E * integer_matrix_cocycle ℚ T), fun i => T' * φ i,
    hh.trans (by rw [hc]), hs, ?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hE]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, smul_neg]
  · rw [← left_kernel_of_one_minus_eps]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [int_matrix_cast_mul, transpose_mul]
    calc (integer_matrix_cocycle ℚ (φ i))ᵀ * (integer_matrix_cocycle ℚ T')ᵀ * (((δ : ℚ) ^ 2)⁻¹ • ((integer_matrix_cocycle ℚ T)ᵀ * E * integer_matrix_cocycle ℚ T)) * (integer_matrix_cocycle ℚ T' * integer_matrix_cocycle ℚ (φ i))
        = ((δ : ℚ) ^ 2)⁻¹ • ((integer_matrix_cocycle ℚ (φ i))ᵀ * (integer_matrix_cocycle ℚ T * integer_matrix_cocycle ℚ T')ᵀ * E * (integer_matrix_cocycle ℚ T * integer_matrix_cocycle ℚ T') * integer_matrix_cocycle ℚ (φ i)) := by
          simp only [transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e2, transpose_smul, transpose_one]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
          rw [show ((δ : ℚ) ^ 2)⁻¹ * ((δ : ℚ) * (δ : ℚ)) = 1 by
            rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 h0)], one_smul]
  · intro i; dsimp only; rw [int_matrix_cast_mul, Matrix.mul_assoc, hj i, ← Matrix.mul_assoc, hj', Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, hu, hu2⟩ := hρ σ
    exact ⟨u, hu, fun i => by dsimp only; rw [int_matrix_cast_mul, Matrix.mul_assoc, hu2 i, ← Matrix.mul_assoc, h_one_le_rho, Matrix.mul_assoc]⟩

end complex_torus_lattice.P.block_diagonal_submatrix_identities

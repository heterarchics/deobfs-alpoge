module
public import Mathlib

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.matrix_border_surjectivity
open Matrix

def matrix_border_extension {R : Type} [CommRing R] {s : ℕ} (M : Matrix (Fin s) (Fin s) R) (a c : Fin s → R) (α : R) :
    Matrix (Fin s ⊕ Unit) (Fin s ⊕ Unit) R :=
  Matrix.fromBlocks M (Matrix.of fun j _ => c j) (Matrix.of fun _ j => a j) (Matrix.of fun _ _ => α)

theorem border_extension_commutes_with_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {s : ℕ} (M : Matrix (Fin s) (Fin s) R)
    (a c : Fin s → R) (α : R) : (matrix_border_extension M a c α).map f = matrix_border_extension (M.map f) (f ∘ a) (f ∘ c) (f α) := by
  ext (i | i) (j | j) <;> simp [matrix_border_extension]

theorem border_extension_det_preserved_under_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {s : ℕ}
    (M : Matrix (Fin s) (Fin s) R) (a c : Fin s → R) (α : R) :
    f (matrix_border_extension M a c α).det = (matrix_border_extension (M.map f) (f ∘ a) (f ∘ c) (f α)).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, border_extension_commutes_with_map]

theorem exists_weight_homomorphism_bound {K : Type} [Field K] {s : ℕ} (M : Matrix (Fin s) (Fin s) K) (hM : M.det ≠ 0)
    (a : Fin s → K) : ∃ y : Fin s → K, ∀ j, a j + ∑ j', y j' * M j' j = 0 := by
  refine ⟨vecMul (-a) M⁻¹, fun j => ?_⟩
  have h : vecMul (vecMul (-a) M⁻¹) M = -a := by
    rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM), vecMul_one]
  have hj := congrFun h j
  have e : ∑ j', (vecMul (-a) M⁻¹) j' * M j' j = (vecMul (vecMul (-a) M⁻¹) M) j := rfl
  rw [e, hj, Pi.neg_apply, add_neg_cancel]

theorem bordered_matrix_det_formula {K : Type} [Field K] {s : ℕ} (M : Matrix (Fin s) (Fin s) K) (hM : M.det ≠ 0) (a c : Fin s → K)
    (α : K) (y : Fin s → K) (hy : ∀ j, a j + ∑ j', y j' * M j' j = 0) :
    (α + ∑ j, y j * c j) * M.det = (matrix_border_extension M a c α).det := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  let _ : Invertible M := M.invertibleOfIsUnitDet hu
  have is_step_fn : vecMul y M = -a := by
    funext j
    have := hy j
    simp only [vecMul, dotProduct, Pi.neg_apply]
    linear_combination this
  have hy' : y = vecMul (-a) M⁻¹ := by
    rw [← is_step_fn, vecMul_vecMul, mul_nonsing_inv _ hu, vecMul_one]
  rw [matrix_border_extension, det_fromBlocks₁₁, invOf_eq_nonsing_inv, mul_comm]
  simp only [det_unique]
  congr 1
  rw [hy']
  simp only [Matrix.sub_apply, of_apply, mul_apply, vecMul, dotProduct, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_mul, sub_eq_add_neg]

theorem surjective_iff_right_invertible {K σ ι : Type} [Field K] [Fintype σ] [Fintype ι] [DecidableEq σ]
    [DecidableEq ι] (N : Matrix σ ι K) : (∀ v : σ → K, ∃ x, N *ᵥ x = v) ↔ ∃ R : Matrix ι σ K, N * R = 1 := by
  constructor
  · intro h
    choose x hx using fun i : σ => h (Pi.single i 1)
    refine ⟨Matrix.of fun k i => x i k, ?_⟩
    ext j i
    have := congrFun (hx i) j
    simp only [mulVec, dotProduct] at this
    simp only [mul_apply, of_apply, this, one_apply, Pi.single_apply]
  · rintro ⟨R, hR⟩ v
    exact ⟨R *ᵥ v, by rw [mulVec_mulVec, hR, one_mulVec]⟩

theorem surjective_iff_diagonal_right_inverse {K σ ι : Type} [Field K] [Fintype σ] [Fintype ι] [DecidableEq σ]
    [DecidableEq ι] (N : Matrix σ ι K) (D : σ → K) (hD : ∀ i, D i ≠ 0) :
    (∃ R : Matrix ι σ K, N * R = Matrix.diagonal D) ↔ ∀ v : σ → K, ∃ x, N *ᵥ x = v := by
  rw [surjective_iff_right_invertible]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R * Matrix.diagonal D⁻¹, ?_⟩
    rw [← Matrix.mul_assoc, hR, diagonal_mul_diagonal]
    ext i j
    simp only [diagonal_apply, one_apply, Pi.inv_apply]
    split_ifs with h
    · subst h; exact mul_inv_cancel₀ (hD i)
    · rfl
  · rintro ⟨R, hR⟩
    exact ⟨R * Matrix.diagonal D, by rw [← Matrix.mul_assoc, hR, Matrix.one_mul]⟩

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.matrix_border_surjectivity

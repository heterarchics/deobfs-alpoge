module
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open Module

private lemma det_identity_row_update {K : Type} [Field K] {n : ℕ} (p : Fin n) (r : Fin n → K) :
    ((1 : Matrix (Fin n) (Fin n) K).updateRow p r).det = r p := by
  have height_bound_bilinear : (1 : Matrix (Fin n) (Fin n) K).updateRow p r =
      ((1 : Matrix (Fin n) (Fin n) K).updateCol p r).transpose := by
    rw [← Matrix.updateRow_transpose, Matrix.transpose_one]
  rw [height_bound_bilinear, Matrix.det_transpose, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

theorem dual_basis_existence_and_ratio {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n g : ℕ}
    (D : Basis (Fin n) K V) (W : Fin g → V →ₗ[K] K) (I₀ : Fin n → Fin g)
    (h : (Matrix.of fun i j => W (I₀ i) (D j)).det ≠ 0) :
    ∃ δ : Basis (Fin n) K V, (∀ i p, W (I₀ i) (δ p) = if i = p then 1 else 0) ∧
      (∀ I : Fin n → Fin g,
        (Matrix.of fun i j => W (I i) (D j)).det / (Matrix.of fun i j => W (I₀ i) (D j)).det =
          (Matrix.of fun i p => W (I i) (δ p)).det) ∧
      ∀ a p, W a (δ p) = (Matrix.of fun i q => W (Function.update I₀ p a i) (δ q)).det := by
  classical
  set A := Matrix.of fun i j => W (I₀ i) (D j) with hA
  have hu : IsUnit A⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero h)
  let δ := D.map (Matrix.toLinearEquiv D A⁻¹ hu)
  have hδ : ∀ k p, W k (δ p) = ∑ j, W k (D j) * A⁻¹ j p := by
    intro k p
    rw [Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hM : ∀ I : Fin n → Fin g,
      (Matrix.of fun i p => W (I i) (δ p)) = (Matrix.of fun i j => W (I i) (D j)) * A⁻¹ := by
    intro I
    ext i p
    simp only [Matrix.of_apply, Matrix.mul_apply, hδ]
  have hypothesis_name : ∀ i p, W (I₀ i) (δ p) = if i = p then 1 else 0 := by
    intro i p
    have hip := congrFun (congrFun (hM I₀) i) p
    rw [← hA, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)] at hip
    simpa [Matrix.one_apply] using hip
  refine ⟨δ, hypothesis_name, fun I => ?_, fun a p => ?_⟩
  · rw [hM, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv]
  · have height_bound_bilinear : (Matrix.of fun i q => W (Function.update I₀ p a i) (δ q)) =
        (1 : Matrix (Fin n) (Fin n) K).updateRow p (fun q => W a (δ q)) := by
      ext i q
      rcases eq_or_ne i p with rfl | hi
      · simp
      · simp [Matrix.updateRow_ne hi, Function.update_of_ne hi, hypothesis_name, Matrix.one_apply]
    rw [height_bound_bilinear, det_identity_row_update]

end valuation_height_bounds_4.derivations_and_power_series_independence

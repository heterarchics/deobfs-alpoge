module
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem ev_X_eq (z : Fin n → WittVector p S) (v : V n) : ev k z (X v) = (z v.1).coeff v.2 := by
  simp [ev]
theorem ev_map_commute (φ : S →ₐ[k] S') (z : Fin n → WittVector p S) (P : MvPolynomial (V n) k) :
    φ (ev k z P) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  have : φ.comp (ev k z) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) := by
    ext v; simp [ev]
  exact DFunLike.congr_fun this P
theorem map_frobenius_compat (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (teichm_ller_lift p k i) = z i := by
  ext j; simp [ev, teichm_ller_lift]
theorem map_coe_WittVector (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (const_nat_is_pred p k S c) = const_nat_is_pred p k S' c := by
  ext j; simp [const_nat_is_pred]
theorem matrix_apply_map_commute (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (H_det_one B z i) =
      H_det_one B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp only [H_det_one, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, map_coe_WittVector]
theorem map_ghostSeries_commute (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (unit_witt_vector p y) = unit_witt_vector p fun j => φ (y j) := by
  ext j; by_cases h : j = 0 <;> simp [unit_witt_vector, h]
theorem map_wittPolynomial_commute (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (fin2_decompose p e i0 y i) = fin2_decompose p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [fin2_decompose, h, map_ghostSeries_commute]
theorem matrix_apply_mul (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    H_det_one B' (H_det_one B z) = H_det_one (B' * B) z := by
  simp only [H_det_one, Matrix.mulVec_mulVec, Matrix.map_mul]
theorem mulVec_one_x (z : Fin n → WittVector p S) :
    H_det_one (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  simp [H_det_one]
theorem mulVec_add_2 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    H_det_one B (fun i => z i + z' i) = fun i => H_det_one B z i + H_det_one B z' i :=
  Matrix.mulVec_add _ z z'
theorem ev_teichmuller_id (P : MvPolynomial (V n) k) : ev k (teichm_ller_lift p k) P = P := by
  have : ev k (teichm_ller_lift p k) = AlgHom.id k (MvPolynomial (V n) k) := by
    ext v : 1; simp [ev, teichm_ller_lift]
  rw [this]; rfl
theorem eval_congr_on_vars {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (ev k z : MvPolynomial (V n) k →+* S))
    (f₂ := (ev k z' : MvPolynomial (V n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [ev]
  · intro v ratio_le_sum_cross _
    simpa [ev] using witt_truncate_eq_iff.1 (h v.1) v.2 (hP ratio_le_sum_cross)
theorem matrix_apply_truncate_congruence {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (H_det_one B z i) = WittVector.truncate m (H_det_one B z' i) := by
  simp only [H_det_one, Matrix.mulVec, dotProduct, map_sum, map_mul, h]

end valuation_weight_filtration

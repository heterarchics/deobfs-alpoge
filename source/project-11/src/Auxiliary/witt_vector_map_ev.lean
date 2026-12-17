module
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem ev_witt_X_is_coeff (z : Fin n → WittVector p S) (v : V n) : ev k z (X v) = (z v.1).coeff v.2 := by
  simp [ev]
theorem ev_map_commute (φ : S →ₐ[k] S') (z : Fin n → WittVector p S) (P : MvPolynomial (V n) k) :
    φ (ev k z P) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  have : φ.comp (ev k z) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) := by
    ext v; simp [ev]
  exact DFunLike.congr_fun this P
theorem map_ev_ghostComponent (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (teichm_ller_lift p k i) = z i := by
  ext j; simp [ev, teichm_ller_lift]
theorem map_coe_WittVector (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (card_le_pow_self p k S c) = card_le_pow_self p k S' c := by
  ext j; simp [card_le_pow_self]
theorem matrix_apply_map_commute (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (base_tag_true B z i) =
      base_tag_true B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp only [base_tag_true, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, map_coe_WittVector]
theorem map_ghostSeries_commute (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (unit_witt_vector p y) = unit_witt_vector p fun j => φ (y j) := by
  ext j; by_cases h : j = 0 <;> simp [unit_witt_vector, h]
theorem map_wittPolynomial_commute (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (adjoin_subalgebra p e i0 y i) = adjoin_subalgebra p e i0 (fun v => φ (y v)) i := by
  by_cases h : i = i0 <;> simp [adjoin_subalgebra, h, map_ghostSeries_commute]
theorem matrix_apply_mul (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    base_tag_true B' (base_tag_true B z) = base_tag_true (B' * B) z := by
  simp only [base_tag_true, Matrix.mulVec_mulVec, Matrix.map_mul]
theorem mulVec_one_x (z : Fin n → WittVector p S) :
    base_tag_true (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  simp [base_tag_true]
theorem mulVec_add_2 (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    base_tag_true B (fun i => z i + z' i) = fun i => base_tag_true B z i + base_tag_true B z' i :=
  Matrix.mulVec_add _ z z'
theorem ev_teichmuller_id (P : MvPolynomial (V n) k) : ev k (teichm_ller_lift p k) P = P := by
  have : ev k (teichm_ller_lift p k) = AlgHom.id k (MvPolynomial (V n) k) := by
    ext v : 1; simp [ev, teichm_ller_lift]
  rw [this]; rfl
theorem ev_witt_truncation_invariant {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [mem_supported] at hP
  refine MvPolynomial.hom_congr_vars (f₁ := (ev k z : MvPolynomial (V n) k →+* S))
    (f₂ := (ev k z' : MvPolynomial (V n) k →+* S)) ?_ ?_ rfl
  · ext c; simp [ev]
  · intro v boolean_component_weight _
    simpa [ev] using witt_truncate_eq_iff.1 (h v.1) v.2 (hP boolean_component_weight)
theorem matrix_apply_truncate_congruence {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (base_tag_true B z i) = WittVector.truncate m (base_tag_true B z' i) := by
  simp only [base_tag_true, Matrix.mulVec, dotProduct, map_sum, map_mul, h]

end valuation_weight_filtration

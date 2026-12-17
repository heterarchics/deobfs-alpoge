module
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k S S' : Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

theorem ev_coeff (z : Fin n → WittVector p S) (v : V n) : ev k z (X v) = (z v.1).coeff v.2 := by
  simp [ev]
theorem ev_commutes_with_alg_hom_graded_ideal_witt_constructions (φ : S →ₐ[k] S') (z : Fin n → WittVector p S) (P : MvPolynomial (V n) k) :
    φ (ev k z P) = ev k (fun i => WittVector.map (φ : S →+* S') (z i)) P := by
  simp only [ev, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp [WittVector.map_coeff]
theorem witt_variable_maps_to_component (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (ev k z : MvPolynomial (V n) k →+* S) (teichm_ller_lift p k i) = z i := by
  ext j
  simp [teichm_ller_lift, ev, WittVector.map_coeff]
theorem witt_map_commutes_with_coeff_embedding (φ : S →ₐ[k] S') (c : WittVector p k) :
    WittVector.map (φ : S →+* S') (ring_hom_agreement_on_vanishing_elements p k S c) = ring_hom_agreement_on_vanishing_elements p k S' c := by
  ext j
  simp [ring_hom_agreement_on_vanishing_elements, WittVector.map_coeff]
theorem witt_matrix_action_commutes_with_map (φ : S →ₐ[k] S') (B : Matrix (Fin n) (Fin n) (WittVector p k))
    (z : Fin n → WittVector p S) (i : Fin n) :
    WittVector.map (φ : S →+* S') (multiplicative_action_instance B z i) =
      multiplicative_action_instance B (fun i => WittVector.map (φ : S →+* S') (z i)) i := by
  simp [multiplicative_action_instance, Matrix.mulVec, dotProduct, map_sum, witt_map_commutes_with_coeff_embedding]
theorem witt_map_commutes_with_ghost (φ : S →+* S') (y : ℕ → S) :
    WittVector.map φ (trivial_intertwining_iff_identity p y) = trivial_intertwining_iff_identity p fun j => φ (y j) := by
  ext j
  by_cases hj : j = 0 <;> simp [trivial_intertwining_iff_identity, hj, WittVector.map_coeff]
theorem witt_map_commutes_with_frobenius_type (φ : S →+* S') (e : Fin n → ℕ) (i0 : Fin n) (y : V n → S) (i : Fin n) :
    WittVector.map φ (p_adic_lift_bound p e i0 y i) = p_adic_lift_bound p e i0 (fun v => φ (y v)) i := by
  simp only [p_adic_lift_bound, map_mul, map_pow, WittVector.map_teichmuller, witt_map_commutes_with_ghost]
  split_ifs <;> simp [witt_map_commutes_with_ghost]
theorem witt_matrix_action_mul (B' B : Matrix (Fin n) (Fin n) (WittVector p k)) (z : Fin n → WittVector p S) :
    multiplicative_action_instance B' (multiplicative_action_instance B z) = multiplicative_action_instance (B' * B) z := by
  unfold multiplicative_action_instance
  rw [Matrix.mulVec_mulVec, Matrix.map_mul]
theorem gl_rep_one (z : Fin n → WittVector p S) :
    multiplicative_action_instance (1 : Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  unfold multiplicative_action_instance
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
theorem matrix_vec_mul_add (B : Matrix (Fin n) (Fin n) (WittVector p k)) (z z' : Fin n → WittVector p S) :
    multiplicative_action_instance B (fun i => z i + z' i) = fun i => multiplicative_action_instance B z i + multiplicative_action_instance B z' i := by
  unfold multiplicative_action_instance
  exact Matrix.mulVec_add _ z z'
theorem ev_of_teichmuller (P : MvPolynomial (V n) k) : ev k (teichm_ller_lift p k) P = P := by
  have hX : (fun v : V n => (teichm_ller_lift p k v.1).coeff v.2) = X := by
    funext v
    simp [teichm_ller_lift]
  simp only [ev, hX, aeval_X_left_apply]
theorem eval_congr_on_vars {m : ℕ} {z z' : Fin n → WittVector p S} {P : MvPolynomial (V n) k}
    (hP : P ∈ supported k {v : V n | v.2 ≤ m})
    (h : ∀ i, WittVector.truncate (m + 1) (z i) = WittVector.truncate (m + 1) (z' i)) :
    ev k z P = ev k z' P := by
  rw [supported_eq_range_rename] at hP
  obtain ⟨Q, rfl⟩ := hP
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  refine congrArg (fun f : _ → S => aeval f Q) (funext fun ⟨v, boolean_component_weight⟩ => ?_)
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.2, Nat.lt_succ_of_le boolean_component_weight⟩) (h v.1)
theorem witt_matrix_action_respects_truncation {m : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z z' : Fin n → WittVector p S}
    (h : ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i : Fin n) :
    WittVector.truncate m (multiplicative_action_instance B z i) = WittVector.truncate m (multiplicative_action_instance B z' i) := by
  simp only [multiplicative_action_instance, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, h]
end valuation_weight_filtration

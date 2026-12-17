module
public import Proofs.generalized_cramer_identity_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.valuation_subring_approximation_4

open MvPolynomial Matrix bounded_height_framework_2.V.primcodable_structure

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g P) (hg : g ≤ g') :
    bounded_height_number_field_conditions g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem bounded_algebraic_dependence_degree_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : has_small_degree_annihilator e t) (he : e ≤ e') :
    has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding hb he, hz⟩

theorem approx_bound_monotone_degree {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x :=
  bounded_algebraic_dependence_degree_monotone h hg

theorem polynomial_approximation_property_monotone {s s' ρ b : ℕ} {ι α β γ K : Type} [Field K] [CharZero K] {w : ι → K} {θ : α → ι}
    {u : β → ι} {v : γ → ι} (h : polynomial_approximation_property_admissible_structure_main_existence s ρ b w θ u v) (hs : s ≤ s') : polynomial_approximation_property_admissible_structure_main_existence s' ρ b w θ u v :=
  fun p _ hp => h p (lt_of_le_of_lt hs hp)

section Maps
variable {R S Q : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g k : ℕ} (A : Fin g → Q → R) (col : Fin k → Q)
  (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)

theorem matrix_map_commutes_with_construction_cone_polynomials_valuations : (submatrix_from_sigma A col σ).map φ = submatrix_from_sigma (fun j q => φ (A j q)) col σ := by
  ext i j
  simp [submatrix_from_sigma]

theorem det_map_commutes_with_construction : φ (submatrix_from_sigma A col σ).det = (submatrix_from_sigma (fun j q => φ (A j q)) col σ).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, matrix_map_commutes_with_construction_cone_polynomials_valuations]

theorem entry_map_commutes_with_construction (i : Fin (g - k)) (j : Fin g) :
    φ (cofactor_expansion_entry A col σ i j) = cofactor_expansion_entry (fun j q => φ (A j q)) col σ i j := by
  unfold cofactor_expansion_entry
  rcases σ.symm j with i' | s
  · simp only [Sum.elim_inl]
    split_ifs
    · exact det_map_commutes_with_construction φ A col σ
    · exact map_zero φ
  · have h : (submatrix_from_sigma (fun j q => φ (A j q)) col σ).adjugate = (submatrix_from_sigma A col σ).adjugate.map φ := by
      rw [← matrix_map_commutes_with_construction_cone_polynomials_valuations, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
    simp [h, vecMul, dotProduct, map_sum]

end Maps

theorem det_column_scaling_identity {K : Type} [Field K] {r k g : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g) (ν : Fin r → Fin g → K)
    (C : Fin k → Fin g → K) {μ : K} (hμ : μ ≠ 0) :
    (Matrix.of fun a b => Sum.elim (fun i j => ν i j / μ) C a (σ b)).det * μ ^ r =
      (Matrix.of fun a b => Sum.elim ν C a (σ b)).det := by
  have h : (Matrix.of fun a b => Sum.elim (fun i j => ν i j / μ) C a (σ b)) =
      Matrix.diagonal (Sum.elim (fun _ => μ⁻¹) fun _ => 1) * Matrix.of fun a b => Sum.elim ν C a (σ b) := by
    ext a b
    rcases a with i | i <;> simp [Matrix.diagonal_mul, div_eq_inv_mul]
  rw [h, det_mul, det_diagonal, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_const_one,
    mul_one]
  rw [one_pow, mul_one, mul_comm, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hμ, one_pow, one_mul]

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.valuation_subring_approximation_4

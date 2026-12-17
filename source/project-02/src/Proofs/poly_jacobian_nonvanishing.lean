module

public import Proofs.height_bound_derivations

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (MainHypothesis mv_polynomial_l1_norm_polynomial_l1_norm_height)

namespace germ_vanishing_polynomial

lemma aeval_optionEquivLeft_eval2 {σ K : Type} [CommRing K] (y : K) (x : σ → K)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim y x) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval x).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

lemma coeff_natAbs_le_height_option_poly_coefficient_lemmas {σ : Type} (P : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm]
    simp

lemma trailing_coeff_val_zero {F : Type} [Field F] (𝒢 : Germ F) {σ : Type} (x : σ → 𝒢.K)
    (hx : ∀ i, x i ∈ 𝒢.z.A) (g : 𝒢.K) (hg : g ∈ 𝒢.z.A) (hg0 : g ≠ 0) (complex_sign_to_zmod2 : 𝒢.z.val g = 0)
    (Q : Polynomial (MvPolynomial σ ℤ)) (hQ : Q.eval₂ (aeval x).toRingHom g = 0) :
    aeval (𝒢.z.val ∘ x) (Q.coeff Q.natTrailingDegree) = 0 := by
  set θ : MvPolynomial σ ℤ →+* 𝒢.z.A := (aeval fun i => (⟨x i, hx i⟩ : 𝒢.z.A)).toRingHom
  have hθ : 𝒢.z.A.subtype.comp θ = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [θ]
    · intro i; simp [θ]
  have h_comp_eq_aeval : 𝒢.z.φ.comp θ = (aeval (𝒢.z.val ∘ x)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [θ]
    · intro i; simp [θ, pointed_stalk_hom.val, hx i]
  set bound_q_P : 𝒢.z.A := ⟨g, hg⟩
  have hgA : bound_q_P ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
  have hφg : 𝒢.z.φ bound_q_P = 0 := by simpa [pointed_stalk_hom.val, hg, bound_q_P] using complex_sign_to_zmod2
  obtain ⟨R, hR⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h1 : Q.eval₂ θ bound_q_P = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ Q θ 𝒢.z.A.subtype bound_q_P
    simp only [Subring.coe_subtype] at this
    rw [this, hθ]
    simpa [bound_q_P] using hQ
  have h2 : R.eval₂ θ bound_q_P = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hgA)
  have h3 : Q.coeff Q.natTrailingDegree = R.coeff 0 := by
    have := Polynomial.coeff_X_pow_mul R Q.natTrailingDegree 0
    rw [← hR, zero_add] at this
    exact this
  have h4 := Polynomial.hom_eval₂ R θ 𝒢.z.φ bound_q_P
  rw [h2, hφg, Polynomial.eval₂_at_zero, map_zero, h_comp_eq_aeval] at h4
  rw [h3]
  exact h4.symm

end germ_vanishing_polynomial

open germ_vanishing_polynomial in
theorem jacobian_nonvanishing_property_witness : germ_vanishing_polynomial := by
  intro F _ 𝒢 X L g hg hg0 complex_sign_to_zmod2 ⟨P, hP0, ⟨total_coeff_degree, hnorm⟩, h_deg_le⟩
  set Q := optionEquivLeft ℤ (Fin 𝒢.s) P
  refine ⟨Q.coeff Q.natTrailingDegree, ?_, ?_, ?_, ?_⟩
  · have hQ : Q ≠ 0 := by simpa [Q] using hP0
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ
  · exact (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans total_coeff_degree
  · intro e
    rw [optionEquivLeft_coeff_coeff]
    exact (coeff_natAbs_le_height_option_poly_coefficient_lemmas _ _).trans hnorm
  · refine trailing_coeff_val_zero 𝒢 𝒢.T 𝒢.mem g hg hg0 complex_sign_to_zmod2 Q ?_
    rw [← aeval_optionEquivLeft_eval2]
    exact h_deg_le

end bounded_height_framework.V.height_bound_roth_theorem

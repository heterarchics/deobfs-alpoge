import Proofs.hensel_dvr_implications

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.bounded_holomorphic_subalgebra

variable {R : Type} [CommRing R]

private lemma smul_eq_algebraMap_mul (r : R) (f : R⸨X⸩) : r • f = algebraMap R R⸨X⸩ r * f := by
  rw [show algebraMap R R⸨X⸩ r = HahnSeries.single 0 r by simp [HahnSeries.algebraMap_apply'],
    HahnSeries.single_zero_mul_eq_smul]

private def linear_form_bounded_holomorphic_subalgebra (l : Fin 3 → R) : quotient_etale_pderiv_vanishing R := ∑ i, C (l i) * MvPolynomial.X i

private lemma linear_form_is_homogeneous_one_bounded_holomorphic_subalgebra (l : Fin 3 → R) : (linear_form_bounded_holomorphic_subalgebra l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i

private lemma aeval_linear_form_bounded_holomorphic_subalgebra (X : Fin 3 → R⸨X⸩) (l : Fin 3 → R) :
    aeval X (linear_form_bounded_holomorphic_subalgebra l) = ∑ i, l i • X i := by
  simp only [linear_form_bounded_holomorphic_subalgebra, map_sum, map_mul, aeval_C, aeval_X, smul_eq_algebraMap_mul]

private def kaehler_span_set (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ where
  carrier := {y | is_integral_over_adjoin X y}
  algebraMap_mem' r := fun l _ => ⟨0, C r, isHomogeneous_C _ _, by simp⟩
  add_mem' := by
    intro a b ha hb l hl
    obtain ⟨n₁, H₁, hH₁, e₁⟩ := ha l hl
    obtain ⟨n₂, H₂, hH₂, e₂⟩ := hb l hl
    refine ⟨n₁ + n₂, H₁ * linear_form_bounded_holomorphic_subalgebra l ^ n₂ + H₂ * linear_form_bounded_holomorphic_subalgebra l ^ n₁, ?_, ?_⟩
    · refine IsHomogeneous.add ?_ ?_
      · simpa using hH₁.mul ((linear_form_is_homogeneous_one_bounded_holomorphic_subalgebra l).pow n₂)
      · simpa [add_comm] using hH₂.mul ((linear_form_is_homogeneous_one_bounded_holomorphic_subalgebra l).pow n₁)
    · simp only [map_add, map_mul, map_pow, aeval_linear_form_bounded_holomorphic_subalgebra, ← e₁, ← e₂]
      ring
  mul_mem' := by
    intro a b ha hb l hl
    obtain ⟨n₁, H₁, hH₁, e₁⟩ := ha l hl
    obtain ⟨n₂, H₂, hH₂, e₂⟩ := hb l hl
    refine ⟨n₁ + n₂, H₁ * H₂, hH₁.mul hH₂, ?_⟩
    simp only [map_mul, ← e₁, ← e₂]
    ring

theorem membership_iff_predicate (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : y ∈ special_subalgebra X ↔ is_integral_over_adjoin X y := by
  have : special_subalgebra X = kaehler_span_set X := Algebra.adjoin_eq (kaehler_span_set X)
  rw [this]
  rfl

private lemma predicate_preserved_under_algebra_hom {X : Fin 3 → R⸨X⸩} {z : R⸨X⸩} (ψ : R⸨X⸩ →ₐ[R] R⸨X⸩)
    (hc : ∀ l : Fin 3 → R, ∑ i, l i * (ψ (X i)).coeff 0 = 0 → ∑ i, l i * (X i).coeff 0 = 0)
    (hz : is_integral_over_adjoin X z) : is_integral_over_adjoin (fun i => ψ (X i)) (ψ z) := by
  intro l hl
  obtain ⟨n, H, hH, e⟩ := hz l (hc l hl)
  refine ⟨n, H, hH, ?_⟩
  have h1 := congrArg ψ e
  simp only [smul_eq_algebraMap_mul, map_mul, map_pow, map_sum, AlgHom.commutes, comp_aeval_apply] at h1 ⊢
  exact h1

theorem subalgebra_map_under_iso (X : Fin 3 → R⸨X⸩) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩)
    (h : ∀ i, (Φ (X i)).coeff 0 = (X i).coeff 0) :
    (special_subalgebra X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = special_subalgebra (Φ ∘ X) := by
  ext y
  rw [Subalgebra.mem_map, membership_iff_predicate]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [membership_iff_predicate] at hz
    exact predicate_preserved_under_algebra_hom (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (fun l hl => by simpa [h] using hl) hz
  · intro hy
    refine ⟨Φ.symm y, ?_, by simp⟩
    rw [membership_iff_predicate]
    have := predicate_preserved_under_algebra_hom (Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩) (X := Φ ∘ X)
      (fun l hl => by simpa [h] using hl) hy
    simpa using this

private lemma aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling {n : ℕ} {H : quotient_etale_pderiv_vanishing R} (hH : H.IsHomogeneous n)
    (X : Fin 3 → R⸨X⸩) (u : R⸨X⸩) : aeval (fun i => u * X i) H = u ^ n * aeval X H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree := hH (mem_support_iff.mp hd)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← total_coeff_degree, Finsupp.weight_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
  ring

theorem subalgebra_invariant_under_unit_scaling (X : Fin 3 → R⸨X⸩) (u : R⸨X⸩) (hu : IsUnit u)
    (h : ∀ i, (u * X i).coeff 0 = (X i).coeff 0) : special_subalgebra (fun i => u * X i) = special_subalgebra X := by
  ext y
  rw [membership_iff_predicate, membership_iff_predicate]
  have hs : ∀ l : Fin 3 → R, ∑ i, l i • (u * X i) = u * ∑ i, l i • X i := fun l => by
    simp only [smul_eq_algebraMap_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro hy l hl
    obtain ⟨n, H, hH, e⟩ := hy l (by simpa [h] using hl)
    refine ⟨n, H, hH, ?_⟩
    rw [hs, mul_pow, aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling hH, mul_left_comm] at e
    exact (hu.pow n).mul_left_cancel e
  · intro hy l hl
    obtain ⟨n, H, hH, e⟩ := hy l (by simpa [h] using hl)
    refine ⟨n, H, hH, ?_⟩
    rw [hs, mul_pow, aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling hH, mul_left_comm, e]

private lemma matrix_vec_mul_coeff_zero (A : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → R⸨X⸩) (i : Fin 3) :
    ((A.map (algebraMap R R⸨X⸩) *ᵥ X) i).coeff 0 = ∑ j, A i j * (X j).coeff 0 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, HahnSeries.coeff_sum, ← smul_eq_algebraMap_mul, HahnSeries.coeff_smul,
    smul_eq_mul]

private lemma invertible_matrix_preserves_valuation {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (A B : Matrix (Fin 3) (Fin 3) R)
    (hBA : B * A = 1) (hy : is_integral_over_adjoin X y) : is_integral_over_adjoin (A.map (algebraMap R R⸨X⸩) *ᵥ X) y := by
  intro l hl
  have hl' : ∑ j, (Aᵀ *ᵥ l) j * (X j).coeff 0 = 0 := by
    rw [← hl]
    simp only [matrix_vec_mul_coeff_zero]
    simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨n, H, hH, e⟩ := hy _ hl'
  refine ⟨n, aeval (B.map C *ᵥ MvPolynomial.X) H, ?_, ?_⟩
  · have hg : ∀ i, ((B.map C *ᵥ MvPolynomial.X) i : quotient_etale_pderiv_vanishing R).IsHomogeneous 1 := fun i => by
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (B i j) j
    have := hH.aeval _ hg
    rwa [one_mul] at this
  · have h_linear_map_2 : ∑ i, l i • (A.map (algebraMap R R⸨X⸩) *ᵥ X) i = ∑ j, (Aᵀ *ᵥ l) j • X j := by
      simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, smul_eq_algebraMap_mul, map_sum,
        map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h_linear_map_2, e, comp_aeval_apply]
    refine congrArg (fun g : Fin 3 → R⸨X⸩ => aeval g H) (funext fun i => ?_)
    have h_poly_identity_4 : (B.map (algebraMap R R⸨X⸩) *ᵥ (A.map (algebraMap R R⸨X⸩) *ᵥ X)) = X := by
      rw [mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _),
        one_mulVec]
    have hi : aeval (A.map (algebraMap R R⸨X⸩) *ᵥ X) ((B.map C *ᵥ MvPolynomial.X) i) =
        (B.map (algebraMap R R⸨X⸩) *ᵥ (A.map (algebraMap R R⸨X⸩) *ᵥ X)) i := by
      simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, aeval_C, aeval_X]
    rw [hi, h_poly_identity_4]

theorem subalgebra_invariant_under_GL (X : Fin 3 → R⸨X⸩) (M : GL (Fin 3) R) :
    special_subalgebra (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = special_subalgebra X := by
  ext y
  rw [membership_iff_predicate, membership_iff_predicate]
  constructor
  · intro hy
    have h := invertible_matrix_preserves_valuation (M⁻¹).1 M.1 (by simp) hy
    rwa [mulVec_mulVec, ← Matrix.map_mul, show (M⁻¹).1 * M.1 = 1 by simp,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at h
  · exact invertible_matrix_preserves_valuation M.1 (M⁻¹).1 (by simp)

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.bounded_holomorphic_subalgebra

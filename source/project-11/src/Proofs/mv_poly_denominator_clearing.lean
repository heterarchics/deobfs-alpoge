import Proofs.height_bound_constructions
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open bounded_height_framework MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

namespace rational_function_split

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def elimination_polynomial_def [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem split_eval_commutes {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem g_prime_lower_bound {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height] at hγ
  have h := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.support_exponent_le_total_degree_polynomial_l1_norm_height _ (mem_support_iff.mpr hγ)
      (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem split_coeff_l1_norm_le_total (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.mv_polynomial_l1_norm_polynomial_l1_norm_height ((split P).coeff β) ≤
        height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.weight_rename_le Sum.swap P)
  unfold height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.mv_polynomial_l1_norm_polynomial_l1_norm_height
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl
            fun x _ => by rw [split, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height] at h
        exact mem_support_iff.mpr h

theorem clear_denominators_height_bound [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent (g + card Ψ * (g * e)) (elimination_polynomial_def g num den P) := by
  have log_height_bound : ∀ β ∈ (split P).support,
      main_estimates_and_descent (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.prod_polynomial_norm_height_bounds Finset.univ
        (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.power_height_bound (hnd f).1 (β f))
              (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.power_height_bound (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((g_prime_lower_bound hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, main_estimates_and_descent g ((split P).coeff β) := fun β =>
    height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_equiv_coeff_preserves_property
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (log_height_bound β hβ).1)
  · change height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.mv_polynomial_l1_norm_polynomial_l1_norm_height _ ≤ _
    calc height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.mv_polynomial_l1_norm_polynomial_l1_norm_height (elimination_polynomial_def g num den P)
        ≤ ∑ β ∈ (split P).support, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.mv_polynomial_l1_norm_polynomial_l1_norm_height ((split P).coeff β) * 2 ^
            (card Ψ * (g * e)) :=
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.coeff_nat_abs_finset_sum_le _ _).trans (Finset.sum_le_sum fun β hβ =>
            (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.coeff_nat_abs_mul_le _ _).trans (Nat.mul_le_mul_left _ (log_height_bound β
                hβ).2))
      _ ≤ height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.mv_polynomial_l1_norm_polynomial_l1_norm_height P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (split_coeff_l1_norm_le_total P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem clear_denominators_eval [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (elimination_polynomial_def g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← split_eval_commutes, eval₂_eq', elimination_polynomial_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((g_prime_lower_bound hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end rational_function_split

open rational_function_split in
theorem denominator_clearing_height_bound_bounded_height_main_theorem : rational_function_split := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ h_log_height_nonneg_2
  choose num den hnum hden kernel_nonzero hrel using hq
  have hnd : ∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => kernel_nonzero f)
  refine ⟨elimination_polynomial_def g num den P, elimination_polynomial_def g num den Q, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 hsize
      (clear_denominators_height_bound hnd hP),
    height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 hsize (clear_denominators_height_bound hnd hQ), ?_, ?_⟩
  · rw [clear_denominators_eval w q hrel hQ.1]
    exact mul_ne_zero hD h_log_height_nonneg_2
  · rw [clear_denominators_eval w q hrel hQ.1, clear_denominators_eval w q hrel hP.1]
    field_simp

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data

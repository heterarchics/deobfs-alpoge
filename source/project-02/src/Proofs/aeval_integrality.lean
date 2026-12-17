import Proofs.hensel_dvr_implications

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.integrality_and_aeval_range

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

variable {K : Type} [Field K]

private lemma aeval_two_var_expand {G : quotient_etale_pderiv_vanishing K} {A : Type} [CommRing A] [Algebra K A] (t : A) :
    aeval ![Polynomial.C t, 1, Polynomial.X] G =
      ∑ d ∈ G.support, Polynomial.C (algebraMap K A (G.coeff d) * t ^ d 0) * Polynomial.X ^ d 2 := by
  rw [aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, Polynomial.algebraMap_apply,
    Polynomial.C_mul, Polynomial.C_pow]
  ring

private lemma integral_element_from_condition {δ : ℕ} {G : quotient_etale_pderiv_vanishing K} {X : Fin 3 → K⸨X⸩} (hP : normalized_hensel_setup δ G X) :
    IsIntegral (Algebra.adjoin K {X 0}) (X 2) := by
  obtain ⟨hG, -, hc, -, h1, ρ, hB⟩ := hP
  set t : Algebra.adjoin K {X 0} := ⟨X 0, Algebra.subset_adjoin rfl⟩
  have total_coeff_degree : ∀ d ∈ G.support, d 0 + d 1 + d 2 = δ := by
    intro d hd
    by_contra kernel_nonzero
    refine (mem_support_iff.mp hd) (hG.coeff_eq_zero ?_)
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  refine ⟨aeval ![Polynomial.C t, 1, Polynomial.X] G, ?_, ?_⟩
  · rw [aeval_two_var_expand]
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one δ ?_ ?_
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := total_coeff_degree d hd; omega)
    · rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (Finsupp.single 2 δ)]
      · simp [hc]
      · intro d hd kernel_nonzero
        rw [ite_eq_right_iff]
        intro he
        exfalso
        apply kernel_nonzero
        have := total_coeff_degree d hd
        ext i
        fin_cases i <;> simp <;> omega
      · intro hn
        exact absurd (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)) hn
  · rw [← Polynomial.aeval_def]
    have key : ∀ H : quotient_etale_pderiv_vanishing K, Polynomial.aeval (X 2) (aeval ![Polynomial.C t, 1, Polynomial.X] H) =
        aeval X H := by
      intro H
      rw [← AlgHom.restrictScalars_apply K, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      refine congrArg (fun v => aeval v H) (funext fun i => ?_)
      fin_cases i <;> simp [t, h1]
    rw [key, hB.1]

private lemma aeval_fin_bot_in_adjoin {P S : Subalgebra K K⸨X⸩} (h_weighted_homog_sum : P ≤ S) {f : K⸨X⸩} (hf : f ∈ S)
    (r : Polynomial P) : Polynomial.aeval f r ∈ S := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (h_weighted_homog_sum a.2) (pow_mem hf n)

private lemma nonzero_poly_eval_gives_divisor {P S : Subalgebra K K⸨X⸩} (h_weighted_homog_sum : P ≤ S) {f : K⸨X⸩}
    (hf : f ∈ S) (rational_in_zmultiples_implies_zero : f ≠ 0) :
    ∀ (n : ℕ) (q : Polynomial P), q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval f q = 0 →
      ∃ c : P, c ≠ 0 ∧ ∃ f' ∈ S, f * f' = (c : K⸨X⸩) := by
  intro n
  induction n with
  | zero =>
    intro q hd zero_character_bounded_denominator hq
    rw [Polynomial.eq_C_of_natDegree_le_zero hd] at hq zero_character_bounded_denominator
    rw [Polynomial.aeval_C] at hq
    have hc0 : q.coeff 0 = 0 := Subtype.ext hq
    exact (zero_character_bounded_denominator (by rw [hc0, map_zero])).elim
  | succ n ih =>
    intro q hd zero_character_bounded_denominator hq
    have hsplit := Polynomial.divX_mul_X_add q
    by_cases h0 : q.coeff 0 = 0
    · have hq' : Polynomial.aeval f q.divX = 0 := by
        rw [← hsplit, h0, map_zero, add_zero, map_mul, Polynomial.aeval_X] at hq
        exact (mul_eq_zero.mp hq).resolve_right rational_in_zmultiples_implies_zero
      refine ih q.divX ?_ ?_ hq'
      · rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega
      · intro h
        exact zero_character_bounded_denominator (by rw [← hsplit, h, h0]; simp)
    · refine ⟨q.coeff 0, h0, -Polynomial.aeval f q.divX, neg_mem (aeval_fin_bot_in_adjoin h_weighted_homog_sum hf _), ?_⟩
      rw [← hsplit, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hq
      have : (algebraMap P K⸨X⸩ (q.coeff 0)) = ((q.coeff 0 : P) : K⸨X⸩) := rfl
      rw [this] at hq
      linear_combination -hq

theorem range_element_has_nonzero_product {δ : ℕ} {G : quotient_etale_pderiv_vanishing K} {X : Fin 3 → K⸨X⸩} (hP : normalized_hensel_setup δ G X)
    {f : K⸨X⸩} (hf : f ∈ (aeval (R := K) X).range) (rational_in_zmultiples_implies_zero : f ≠ 0) :
    ∃ f' ∈ (aeval (R := K) X).range, ∃ N : Polynomial K, N ≠ 0 ∧ f * f' = Polynomial.aeval (X 0) N := by
  have h_weighted_homog_sum : Algebra.adjoin K {X 0} ≤ (aeval (R := K) X).range :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨MvPolynomial.X 0, aeval_X _ _⟩)
  have hint : IsIntegral (Algebra.adjoin K {X 0}) f := by
    have hle : (aeval (R := K) X).range ≤ (integralClosure (Algebra.adjoin K {X 0}) K⸨X⸩).restrictScalars K := by
      rw [← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
      fin_cases i
      · exact isIntegral_algebraMap (R := Algebra.adjoin K {X 0}) (A := K⸨X⸩)
          (x := ⟨X 0, Algebra.subset_adjoin rfl⟩)
      · simp only [Fin.mk_one, Fin.isValue]
        rw [hP.2.2.2.2.1]
        exact isIntegral_one
      · exact integral_element_from_condition hP
    exact hle hf
  obtain ⟨q, hqm, hq⟩ := hint
  obtain ⟨c, hc, f', hf', he⟩ := nonzero_poly_eval_gives_divisor h_weighted_homog_sum hf rational_in_zmultiples_implies_zero q.natDegree q le_rfl
    hqm.ne_zero (by rw [Polynomial.aeval_def]; exact hq)
  have hmem : (c : K⸨X⸩) ∈ (Polynomial.aeval (R := K) (X 0)).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact c.2
  obtain ⟨N, hN⟩ := hmem
  refine ⟨f', hf', N, ?_, by rw [he, ← hN]; rfl⟩
  rintro rfl
  apply hc
  exact Subtype.ext (by simpa using hN.symm)

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hahn_series_homogeneous.integrality_and_aeval_range

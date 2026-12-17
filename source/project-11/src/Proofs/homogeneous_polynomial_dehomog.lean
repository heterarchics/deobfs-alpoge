import Proofs.diophantine_auxiliary_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 MvPolynomial

def mv_polynomial_to_univariate (F : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)

theorem dehomogenize_eval_eq (F : MvPolynomial (Fin 2) ℤ) (t : ℤ) :
    (mv_polynomial_to_univariate F).eval t = eval_two_var F t 1 := by
  unfold mv_polynomial_to_univariate eval_two_var
  rw [MvPolynomial.eval_eq', Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem homogeneous_support_degree_sum_diophantine_approximation_bounds_3_4 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem dehomogenize_natDegree_le {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    (mv_polynomial_to_univariate F).natDegree ≤ d := by
  unfold mv_polynomial_to_univariate
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := homogeneous_support_degree_sum_diophantine_approximation_bounds_3_4 hF hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem dehomogenize_coeff_eq {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : (mv_polynomial_to_univariate F).coeff (m 0) = F.coeff m := by
  unfold mv_polynomial_to_univariate
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single m]
  · simp
  · intro m' hm' kernel_nonzero
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply kernel_nonzero
      have h1 := homogeneous_support_degree_sum_diophantine_approximation_bounds_3_4 hF hm
      have h2 := homogeneous_support_degree_sum_diophantine_approximation_bounds_3_4 hF hm'
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.mk_one, Fin.isValue]
        omega
    · rfl
  · intro h
    exact absurd hm h

theorem dehomogenize_ne_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (h0 : F ≠ 0) : mv_polynomial_to_univariate F ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm' : m ∈ F.support := mem_support_iff.mpr hm
  intro hp
  have := dehomogenize_coeff_eq hF hm'
  rw [hp, Polynomial.coeff_zero] at this
  exact hm this.symm

theorem exists_nonvanishing_neg_point {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : height_bound_framework d F) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d + 1 ∧ eval_two_var F (-(j : ℤ)) 1 ≠ 0 := by
  have h0 : F ≠ 0 := by
    rintro rfl
    have h2 := hF.2
    rw [map_zero] at h2
    exact not_squarefree_zero h2
  by_contra cubic_diophantine_bound_for_helper_fn
  push_neg at cubic_diophantine_bound_for_helper_fn
  apply dehomogenize_ne_zero hF.1 h0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (mv_polynomial_to_univariate F)
    (f := fun i : Fin (d + 1) => -((i : ℕ) + 1 : ℤ)) ?_ ?_ ?_
  · intro a b hab
    simp only [neg_inj] at hab
    exact Fin.ext (by exact_mod_cast (add_right_cancel hab))
  · intro i
    rw [dehomogenize_eval_eq]
    have := cubic_diophantine_bound_for_helper_fn ((i : ℕ) + 1) (by omega) (by omega)
    simpa using this
  · simpa using Nat.lt_succ_of_le (dehomogenize_natDegree_le hF.1)

end multivariate_polynomial_homogeneous.liouville_witt_cardinality

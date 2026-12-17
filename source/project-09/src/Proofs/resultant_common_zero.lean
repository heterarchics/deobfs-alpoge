module
public import Proofs.homogeneous_ideal_membership_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership

open MvPolynomial

namespace resultant_common_zero

theorem finSuccEquiv_eval_aeval_comm {K L : Type} [Field K] [Field L] [Algebra K L] {q : ℕ}
    (f : MvPolynomial (Fin (q + 1)) K) (t : Fin q → L) (T : L) :
    ((finSuccEquiv K q f).map (aeval t).toRingHom).eval T = aeval (Fin.cons T t) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [finSuccEquiv_apply]
  | add p r hp hr => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hr]
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, finSuccEquiv_X_zero, Polynomial.map_X,
        Polynomial.eval_X, aeval_X, Fin.cons_zero]
    · simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, finSuccEquiv_X_succ, Polynomial.map_C,
        Polynomial.eval_C, aeval_X, Fin.cons_succ]
      exact congrArg _ (aeval_X t j)

theorem fin_succ_equiv_homogeneous_nat_degree {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (hf : f.IsHomogeneous m) : (finSuccEquiv K q f).natDegree ≤ m := by
  by_cases h0 : f = 0
  · simp [h0]
  rw [Polynomial.natDegree_le_iff_degree_le, degree_finSuccEquiv h0, ← hf.totalDegree h0]
  exact_mod_cast degreeOf_le_totalDegree f 0

theorem finSuccEquiv_coeff_monomial_one {K : Type} [Field K] {q m : ℕ} {f : MvPolynomial (Fin (q + 1)) K}
    (hf : f.IsHomogeneous m) (h1 : f.coeff (Finsupp.single 0 m) = 1) : (finSuccEquiv K q f).coeff m = 1 := by
  ext s
  rw [finSuccEquiv_coeff_coeff, coeff_one]
  by_cases hs : s = 0
  · subst hs
    simp [Finsupp.cons_zero_eq_single_zero, h1]
  · rw [ite_eq_right_iff.2 (fun h => absurd h.symm hs)]
    by_contra kernel_nonzero
    have hw := hf kernel_nonzero
    rw [show (Finsupp.weight (1 : Fin (q + 1) → ℕ)) = Finsupp.degree from Finsupp.degree_eq_weight_one.symm,
      Finsupp.degree_eq_sum, Fin.sum_univ_succ] at hw
    simp only [Finsupp.cons_zero, Finsupp.cons_succ] at hw
    have hpos : 0 < ∑ i, s i := by
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
        by_contra cubic_diophantine_bound_for_helper_fn
        exact hs (Finsupp.ext fun i => not_not.1 fun h => cubic_diophantine_bound_for_helper_fn ⟨i, h⟩)
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (Finset.single_le_sum (by simp) (Finset.mem_univ i))
    omega

end resultant_common_zero

open resultant_common_zero in
theorem resultant_common_zero_placeholder : resultant_common_zero := by
  intro K L _ _ _ _ q m f g hm hf hf1 hg t ht
  set φ : MvPolynomial (Fin q) K →+* L := (aeval t).toRingHom with hφ
  have h_measurable_2 : (finSuccEquiv K q f).Monic := by
    have hc := finSuccEquiv_coeff_monomial_one hf hf1
    have hd : (finSuccEquiv K q f).natDegree = m :=
      le_antisymm (fin_succ_equiv_homogeneous_nat_degree hf)
        (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hc]
  have h_exists_f : ((finSuccEquiv K q f).map φ).natDegree = m := by
    rw [h_measurable_2.natDegree_map]
    exact le_antisymm (fin_succ_equiv_homogeneous_nat_degree hf)
      (Polynomial.le_natDegree_of_ne_zero (by rw [finSuccEquiv_coeff_monomial_one hf hf1]; exact one_ne_zero))
  have h_field_range : ((finSuccEquiv K q f).map φ).Monic := h_measurable_2.map φ
  have h_log_height_bound_6 : ((finSuccEquiv K q g).map φ).natDegree ≤ m :=
    (Polynomial.natDegree_map_le).trans (fin_succ_equiv_homogeneous_nat_degree hg)
  have hres : ((finSuccEquiv K q f).map φ).resultant ((finSuccEquiv K q g).map φ)
      ((finSuccEquiv K q f).map φ).natDegree m = 0 := by
    rw [h_exists_f, Polynomial.resultant_map_map]
    exact ht
  rw [Polynomial.resultant_eq_prod_eval _ _ _ h_log_height_bound_6 (IsAlgClosed.splits _), h_field_range.leadingCoeff, one_pow,
    one_mul, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hres
  obtain ⟨T, hT, h_threshold_le_t⟩ := hres
  refine ⟨T, ?_, ?_⟩
  · rw [← finSuccEquiv_eval_aeval_comm]
    exact ((Polynomial.mem_roots h_field_range.ne_zero).1 hT)
  · rw [← finSuccEquiv_eval_aeval_comm]
    exact h_threshold_le_t

end bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership

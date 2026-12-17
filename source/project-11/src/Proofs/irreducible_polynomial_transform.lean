import Proofs.homogenize_swap_monic

namespace multivariate_polynomial_homogeneous.counting_degree_bounds
open bounded_height_framework
open Polynomial D

private theorem mv_polynomial_map_homogeneous_commutes {F K : Type} [Field F] [Field K] (φ : F →+* K) (f : F[X]) (n : ℕ) :
    MvPolynomial.map φ (homogenize_swap f n) = homogenize_swap (f.map φ) n := by
  simp [homogenize_swap, MvPolynomial.map_rename, Polynomial.homogenize_map]

private theorem map_commutes_diophantine_height_bounds_3 {F K : Type} [Field F] [Field K] (φ : F →+* K) (f : F[X]) (n N : ℕ) :
    (monic_poly_from_homogenize f n N).map (MvPolynomial.map φ) = monic_poly_from_homogenize (f.map φ) n N := by
  simp [monic_poly_from_homogenize, mv_polynomial_map_homogeneous_commutes]

private theorem aeval_homogeneous_reconstruction {K : Type} [Field K] {p : K[X]} {m : ℕ} (hm : p.natDegree ≤ m) :
    MvPolynomial.aeval ![(1 : K[X]), X] (homogenize_swap p m) = p := by
  rw [homogenize_swap, MvPolynomial.aeval_rename]
  have hc : (![(1 : K[X]), X] ∘ Equiv.swap (0 : Fin 2) 1) = ![X, 1] := by
    funext i; fin_cases i <;> rfl
  rw [hc, Polynomial.aeval_homogenize_X_one p hm]

private theorem irreducible_binomial {K : Type} [Field K] {g l : analytic_growth_bounds K} (hl : Prime l)
    (hg : l ∣ g) (hg2 : ¬ l ^ 2 ∣ g) {N : ℕ} (hN : 1 ≤ N) :
    Irreducible (X ^ N - C g : (analytic_growth_bounds K)[X]) := by
  have hP : (Ideal.span {l}).IsPrime := (Ideal.span_singleton_prime hl.ne_zero).mpr hl
  have h_nat_degree_bound : (X ^ N - C g : (analytic_growth_bounds K)[X]).Monic := monic_X_pow_sub_C _ (by omega)
  have total_coeff_degree : (X ^ N - C g : (analytic_growth_bounds K)[X]).degree = N := degree_X_pow_sub_C (by omega) g
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ h_nat_degree_bound.isPrimitive
  · rw [h_nat_degree_bound.leadingCoeff]
    exact (Ideal.ne_top_iff_one _).mp hP.ne_top
  · intro k hk
    rw [total_coeff_degree, Nat.cast_lt] at hk
    rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hk.ne]
    split_ifs
    · rw [zero_sub]
      exact neg_mem (Ideal.mem_span_singleton.mpr hg)
    · simp
  · rw [total_coeff_degree]
    exact_mod_cast (show 0 < N by omega)
  · rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right (show (0 : ℕ) ≠ N by omega), ite_eq_left rfl,
        zero_sub,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
    exact hg2

private theorem irreducible_transformed_squarefree {K : Type} [Field K] {f : K[X]} (hf : Squarefree f)
    {r : K} (hr : f.IsRoot r) {n N : ℕ} (hn : f.natDegree = n) (hN : 1 ≤ N) :
    Irreducible (monic_poly_from_homogenize f n N) := by
  obtain ⟨q, hfq⟩ : ∃ q, (X - C r) * q = f := ⟨_, mul_divByMonic_eq_iff_isRoot.mpr hr⟩
  have zero_character_bounded_denominator : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfq
    exact hf.ne_zero hfq.symm
  have hq_bound : q.natDegree + 1 = n := by
    rw [← hn, ← hfq, natDegree_mul (X_sub_C_ne_zero r) zero_character_bounded_denominator, natDegree_X_sub_C, add_comm]
  have hl : homogenize_swap (X - C r) 1 = MvPolynomial.X 1 - MvPolynomial.C r * MvPolynomial.X 0 := by
    simp [homogenize_swap, homogenize_sub, homogenize_X, homogenize_C]
  have log_height_division_bound : homogenize_swap (X - C r) 1 ∣ homogenize_swap f n := by
    rw [← hfq, ← hq_bound, add_comm]
    simp only [homogenize_swap]
    rw [homogenize_mul _ _ (natDegree_X_sub_C r).le le_rfl, map_mul]
    exact dvd_mul_right _ _
  have hnot : ¬ homogenize_swap (X - C r) 1 ^ 2 ∣ homogenize_swap f n := by
    rintro ⟨h, hh⟩
    have hT := congrArg (MvPolynomial.aeval ![(1 : K[X]), X]) hh
    rw [map_mul, map_pow, aeval_homogeneous_reconstruction hn.le, aeval_homogeneous_reconstruction (natDegree_X_sub_C r).le] at hT
    exact not_isUnit_X_sub_C r (hf _ ⟨MvPolynomial.aeval ![(1 : K[X]), X] h, by rw [hT, sq]⟩)
  have hprime : Prime (homogenize_swap (X - C r) 1) := by
    rw [hl]
    apply Irreducible.prime
    apply MvPolynomial.irreducible_of_totalDegree_eq_one
    · apply le_antisymm
      · refine (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (MvPolynomial.totalDegree_X _).le ?_)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
      · have hmem : Finsupp.single (1 : Fin 2) 1 ∈
            (MvPolynomial.X 1 - MvPolynomial.C r * MvPolynomial.X 0 : analytic_growth_bounds K).support := by
          rw [MvPolynomial.mem_support_iff]
          simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff]
        simpa using MvPolynomial.le_totalDegree hmem
    · intro x hx
      have h1 := hx (Finsupp.single 1 1)
      have hc : (MvPolynomial.X 1 - MvPolynomial.C r * MvPolynomial.X 0 : analytic_growth_bounds K).coeff
          (Finsupp.single 1 1) = 1 := by
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, Finsupp.single_eq_single_iff]
      rw [hc] at h1
      exact isUnit_of_dvd_one h1
  exact irreducible_binomial hprime log_height_division_bound hnot hN

private theorem irreducible_transformed_nonzero {K : Type} [Field K] {f : K[X]} (hf : f ≠ 0) {n N : ℕ}
    (hn : f.natDegree + 1 = n) (hN : 1 ≤ N) : Irreducible (monic_poly_from_homogenize f n N) := by
  have log_height_division_bound : MvPolynomial.X 0 ∣ homogenize_swap f n := by
    have h := homogenize_mul (1 : K[X]) f (m := 1) (n := f.natDegree) (by simp) le_rfl
    rw [one_mul, add_comm, hn, homogenize_one, pow_one] at h
    rw [homogenize_swap, h, map_mul]
    simp only [MvPolynomial.rename_X, Equiv.swap_apply_right]
    exact dvd_mul_right _ _
  have hnot : ¬ MvPolynomial.X 0 ^ 2 ∣ homogenize_swap f n := by
    rintro ⟨h, hh⟩
    have hc := congrArg
      (fun p : analytic_growth_bounds K => p.coeff (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 f.natDegree)) hh
    have hle : ¬ Finsupp.single (0 : Fin 2) 2 ≤
        Finsupp.single 0 1 + Finsupp.single 1 f.natDegree := by
      intro hle
      have h0 := hle 0
      simp at h0
    have hs : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 f.natDegree =
        (Finsupp.single (0 : Fin 2) f.natDegree + Finsupp.single 1 1).mapDomain
          (Equiv.swap (0 : Fin 2) 1) := by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', ite_eq_right hle, hs,
        homogenize_swap,
      MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective,
      Polynomial.coeff_homogenize] at hc
    simp [hn, hf] at hc
  exact irreducible_binomial MvPolynomial.X_prime log_height_division_bound hnot hN

theorem irreducible_map_algebraic_closure {F : Type} [Field F] [CharZero F] {f : F[X]} (hf : Squarefree f)
    {n N : ℕ}
    (hN : 1 ≤ N) (hn : f.natDegree = n ∨ f.natDegree + 1 = n) (hn1 : 1 ≤ n) :
    Irreducible ((monic_poly_from_homogenize f n N).map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) := by
  rw [map_commutes_diophantine_height_bounds_3]
  have hsq : Squarefree (f.map (algebraMap F (AlgebraicClosure F))) :=
    (PerfectField.separable_iff_squarefree.mpr hf).map.squarefree
  have total_coeff_degree : (f.map (algebraMap F (AlgebraicClosure F))).natDegree = f.natDegree := natDegree_map _
  rcases hn with hn | hn
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (f.map (algebraMap F (AlgebraicClosure F))) (by
      rw [degree_eq_natDegree hsq.ne_zero, total_coeff_degree]
      exact_mod_cast (show f.natDegree ≠ 0 by omega))
    exact irreducible_transformed_squarefree hsq hr (total_coeff_degree.trans hn) hN
  · exact irreducible_transformed_nonzero hsq.ne_zero (by rw [total_coeff_degree]; exact hn) hN

end multivariate_polynomial_homogeneous.counting_degree_bounds

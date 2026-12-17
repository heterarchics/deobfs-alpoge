import Proofs.galois_bounded_approximation

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures MvPolynomial
open scoped Classical

namespace partial_derivative_degree

lemma all_partial_derivs_zero_implies_constant_partial_derivative_degree {n : ℕ} (q : MvPolynomial (Fin n) ℤ) (h : ∀ i, pderiv i q = 0) :
    q = C (q.coeff 0) := by
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hm (Finsupp.ext fun j => (hc j).symm)
    have hmi : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs with hj
      · subst hj; omega
      · omega
    have h2 := congrArg (fun p : MvPolynomial (Fin n) ℤ => p.coeff (m - Finsupp.single i 1)) (h i)
    simp only [coeff_pderiv, hmi, AddMonoidAlgebra.coeff_zero] at h2
    rcases mul_eq_zero.mp h2 with h1 | h1
    · exact h1
    · exfalso
      omega

lemma pderiv_total_degree_lt {n : ℕ} (q : MvPolynomial (Fin n) ℤ) (i : Fin n)
    (h : pderiv i q ≠ 0) : (pderiv i q).totalDegree < q.totalDegree := by
  have key : ∀ m ∈ (pderiv i q).support, (m.sum fun _ e => e) + 1 ≤ q.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hq : m + Finsupp.single i 1 ∈ q.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, zero_mul] at hm
      exact hm rfl
    have := le_totalDegree hq
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
  have kernel_nonzero : (pderiv i q).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨m, hm, term_qrlifi⟩ :=
    Finset.exists_mem_eq_sup (pderiv i q).support kernel_nonzero (fun s => s.sum fun _ e => e)
  have total_coeff_degree : (pderiv i q).totalDegree = m.sum fun _ e => e := term_qrlifi
  have := key m hm
  omega

lemma h_vanishes_on_U (N : ℕ) : ∀ {n : ℕ} (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → q.totalDegree < N →
    ∃ Y : Finset (MvPolynomial (Fin n) ℤ), ∀ b : Fin n → dual_algebraic_closure_Q, aeval b q = 0 →
      ∃ q' ∈ Y, aeval b q' = 0 ∧ braid_vector b q' ≠ 0 := by
  induction N with
  | zero => intro n q _ h; omega
  | succ N ih =>
    intro n q hq total_coeff_degree
    have hY : ∀ i, ∃ Y : Finset (MvPolynomial (Fin n) ℤ), pderiv i q ≠ 0 →
        ∀ b : Fin n → dual_algebraic_closure_Q, aeval b (pderiv i q) = 0 →
          ∃ q' ∈ Y, aeval b q' = 0 ∧ braid_vector b q' ≠ 0 := by
      intro i
      by_cases hi : pderiv i q = 0
      · exact ⟨∅, fun h => (h hi).elim⟩
      · obtain ⟨Y, hY⟩ := ih (pderiv i q) hi
          (by have := pderiv_total_degree_lt q i hi; omega)
        exact ⟨Y, fun _ => hY⟩
    choose Y hY using hY
    refine ⟨insert q (Finset.univ.biUnion Y), fun b hb => ?_⟩
    by_cases hg : braid_vector b q = 0
    · have hd : ∃ i, pderiv i q ≠ 0 := by
        by_contra hc
        push Not at hc
        have hc' := all_partial_derivs_zero_implies_constant_partial_derivative_degree q hc
        rw [hc', aeval_C, eq_intCast, Int.cast_eq_zero] at hb
        exact hq (by rw [hc', hb, C_0])
      obtain ⟨i, hi⟩ := hd
      obtain ⟨q', hq', h1, h2⟩ := hY i hi b (congrFun hg i)
      exact ⟨q', Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq'⟩),
        h1, h2⟩
    · exact ⟨q, Finset.mem_insert_self _ _, hb, hg⟩

end partial_derivative_degree

theorem partial_derivative_degree : theorem_type_6 := by
  intro n q hq
  exact partial_derivative_degree.h_vanishes_on_U (q.totalDegree + 1) q hq (Nat.lt_succ_self _)

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem

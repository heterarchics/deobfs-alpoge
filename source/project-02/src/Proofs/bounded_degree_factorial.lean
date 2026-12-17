import Proofs.bounded_height_approximation
import Proofs.polynomial_coefficient_abs_sum
import Proofs.partial_deriv_degree

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.main_approximation_theorem Module NumberField special_subvariety_dynamical_conjectures MvPolynomial
open scoped Classical

namespace bounded_degree_factorial_divisor

open partial_derivative_degree

lemma h_vanishes_on_U (N : ℕ) : ∀ {n : ℕ} (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → q.totalDegree < N →
    ∃ Y : Finset (MvPolynomial (Fin n) ℤ), (∀ q' ∈ Y, mv_poly_size q' ≤ mv_poly_size q * N.factorial) ∧
      ∀ b : Fin n → dual_algebraic_closure_Q, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ braid_vector b q' ≠ 0 := by
  induction N with
  | zero => intro n q _ h; omega
  | succ N ih =>
    intro n q hq total_coeff_degree
    have hY : ∀ i, ∃ Y : Finset (MvPolynomial (Fin n) ℤ), (∀ q' ∈ Y, mv_poly_size q' ≤ mv_poly_size q * (N + 1).factorial) ∧
        (pderiv i q ≠ 0 → ∀ b : Fin n → dual_algebraic_closure_Q, aeval b (pderiv i q) = 0 →
          ∃ q' ∈ Y, aeval b q' = 0 ∧ braid_vector b q' ≠ 0) := by
      intro i
      by_cases hi : pderiv i q = 0
      · exact ⟨∅, by simp, fun h => (h hi).elim⟩
      · have hlt := pderiv_total_degree_lt q i hi
        obtain ⟨Y, hb, hY⟩ := ih (pderiv i q) hi (by omega)
        refine ⟨Y, fun q' hq' => (hb q' hq').trans ?_, fun _ => hY⟩
        rw [Nat.factorial_succ, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        rw [mv_poly_coeff_nat_abs_sum.mv_polynomial_degree_decomposition, mv_poly_coeff_nat_abs_sum.mv_polynomial_degree_decomposition, add_mul]
        exact Nat.add_le_add (hlt.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
          ((mv_poly_coeff_nat_abs_sum.nat_abs_sum_pderiv_le i q).trans (Nat.mul_le_mul_left _ total_coeff_degree.le))
    choose Y hB hY using hY
    refine ⟨insert q (Finset.univ.biUnion Y), fun q' hq' => ?_, fun b hb => ?_⟩
    · rcases Finset.mem_insert.1 hq' with rfl | h
      · exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
        exact hB i q' hi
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

end bounded_degree_factorial_divisor

theorem main_result_direct_propositional_equivalence : bounded_degree_factorial_divisor :=
  ⟨fun a => a * (a + 1).factorial, by fun_prop, fun _ q hq =>
    bounded_degree_factorial_divisor.h_vanishes_on_U (mv_poly_size q + 1) q hq (Nat.lt_succ_of_le (Nat.le_add_right _ _))⟩

end bounded_height_framework.algebraic_independence_bounding

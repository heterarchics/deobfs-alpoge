import Mathlib
import Proofs.hecke_algebraicity_finiteness
import Proofs.sl2_matrix_divisibility

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.C

namespace polynomial_erase_product

theorem nonvanishing_diagonal_or_cross (left_kernel_of_one_minus_eps : abc_analytic_foundation.J.relation_preserves_property_hecke_relation_j_invariant) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : weight_partition x i k) :
    pairwise_separation_condition x i k ∨ (i ≠ k ∧ pairwise_separation_condition x i i ∧ pairwise_separation_condition x k k) := by
  unfold weight_partition at h
  by_cases hik : i = k
  · left
    unfold pairwise_separation_condition
    rw [if_pos hik] at h ⊢
    exact h
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h
    by_cases hc : j_invariant_of_algebraic_tau (x i)
    · right
      refine ⟨hik, ?_, ?_⟩
      · unfold pairwise_separation_condition
        rw [if_pos rfl]
        exact hc
      · unfold pairwise_separation_condition
        rw [if_pos rfl]
        exact (left_kernel_of_one_minus_eps N _ _ hN).1 hc
    · left
      unfold pairwise_separation_condition
      rw [if_neg hik]
      exact ⟨hc, N, hN⟩

def epsilon_M {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (t : Fin n × Fin n × Fin n × Fin n) : Set (Fin n → ℂ) :=
  {x | x ∈ complex_affine_variety p ∧ s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2) ∧ pairwise_separation_condition x t.1 t.2.1 ∧
    pairwise_separation_condition x t.2.2.1 t.2.2.2}

theorem ideal_finite_set_property {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    {p : Ideal (MvPolynomial (Fin n) K)} (h : generic_j_and_hecke_condition p) (T : Finset (Fin n)) :
    generic_coordinates T p :=
  ⟨fun i _ c hc => h.1 i c hc, fun i _ k _ N hik => h.2 i k N hik⟩

theorem distinct_indices_distinct_diagonals {n : ℕ} {a b : Fin n} (h : a ≠ b) : s(a, a) ≠ s(b, b) := by
  intro he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h h1

end polynomial_erase_product

open polynomial_erase_product in
theorem main_result_from_conditions_abc_hecke_algebraicity (hC : reduction_and_galois_descent) (left_kernel_of_one_minus_eps : abc_analytic_foundation.J.relation_preserves_property_hecke_relation_j_invariant) : main_conclusion_is_finite_special_pairs := by
  intro A B hA hU K _ _ _ n p hp hdim h_contradiction
  have hfin : ∀ t : Fin n × Fin n × Fin n × Fin n, (epsilon_M p t).Finite := by
    intro t
    by_cases kernel_nonzero : s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2)
    · exact (hC A B hA hU K n p hp (le_of_eq hdim) t.1 t.2.1 t.2.2.1 t.2.2.2 kernel_nonzero
        (ideal_finite_set_property h_contradiction _)).subset (fun x hx => ⟨hx.1, hx.2.2.1, hx.2.2.2⟩)
    · exact Set.finite_empty.subset (fun x hx => (kernel_nonzero hx.2.1).elim)
  refine (Set.finite_iUnion hfin).subset ?_
  rintro x ⟨hx, i, k, i', k', kernel_nonzero, h1, h2⟩
  rw [Set.mem_iUnion]
  rcases nonvanishing_diagonal_or_cross left_kernel_of_one_minus_eps h1 with g1 | ⟨hik, ga, gb⟩
  · rcases nonvanishing_diagonal_or_cross left_kernel_of_one_minus_eps h2 with g2 | ⟨hik', a_i_in_sphere_radius_one, gb'⟩
    · exact ⟨(i, k, i', k'), hx, kernel_nonzero, g1, g2⟩
    · exact ⟨(i', i', k', k'), hx, distinct_indices_distinct_diagonals hik', a_i_in_sphere_radius_one, gb'⟩
  · exact ⟨(i, i, k, k), hx, distinct_indices_distinct_diagonals hik, ga, gb⟩

theorem unconditional_main_result_abc_hecke_algebraicity : final_implication_to_main_abc_hecke_algebraicity := fun hC left_kernel_of_one_minus_eps => main_result_from_conditions_abc_hecke_algebraicity hC left_kernel_of_one_minus_eps

theorem main_result_from_hC (hC : reduction_and_galois_descent) : main_conclusion_is_finite_special_pairs := main_result_from_conditions_abc_hecke_algebraicity hC abc_analytic_foundation.J.hecke_relation_preserves_algebraic_conjugacy_hecke_relation_j_invariant

end abc_analytic_foundation.C

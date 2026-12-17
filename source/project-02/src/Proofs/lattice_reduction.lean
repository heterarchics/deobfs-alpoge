import Proofs.eigenvalue_decomposition

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

theorem is_lattice_reduction_main_3 : rank_two_boundedness_prop := by
  intro n D m shift_two_2 polynomial_seventh_power_bound sum build_step_result
  have cut : ∀ k ≤ n, ∑ i ∈ range k, m i + ∑ i ∈ Ico k n, m i = D ∧ k * ∑ i ∈ Ico k n, m i ≤ ∑ i ∈ range n, m i * i :=
    fun k hk => ⟨(sum_range_add_sum_Ico _ hk).trans sum, by
      rw [mul_sum, ← sum_range_add_sum_Ico _ hk]
      exact le_add_left (sum_le_sum fun i hi => mul_comm (m i) i ▸ Nat.mul_le_mul_right _ (mem_Ico.1 hi).1)⟩
  obtain ⟨a1, a2⟩ := cut 1 (by omega)
  rcases lt_or_ge D 10 with h | h
  · exact ⟨(Nat.mul_le_mul_right _ (by omega : n ≤ 2000)).trans (by omega), by omega⟩
  obtain ⟨k, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ : ∃ k, 2 * k ≤ n ∧ 10 * k ≤ D ∧ n ≤ 400 * k := ⟨max 1 (n / 200), by omega⟩
  obtain ⟨exponential_size_bound, product_le_exponential⟩ := cut k (by omega)
  have card_le_two_pow_threshold := sum_le_card_nsmul (range k) _ _ fun i _ => build_step_result i
  rw [← mul_sum, card_range, smul_eq_mul] at card_le_two_pow_threshold
  have complex_expression_le_bound := Nat.mul_le_mul_right D ceiling_quotient_formula
  have bound_le_two_pow_threshold : 3 * ∑ i ∈ range k, m i ≤ 3 * k + 2 * D := le_of_mul_le_mul_left (a := n) (by linarith) (by omega)
  have poly_struct_invariance : n * D ≤ 2000 * ∑ i ∈ range n, m i * i :=
    (Nat.mul_le_mul unit_shift_lemma (by omega : D ≤ 5 * ∑ i ∈ Ico k n, m i)).trans (by linarith)
  refine ⟨(Nat.mul_le_mul_left n (by omega)).trans poly_struct_invariance, fun h => ?_⟩
  have := Nat.mul_le_mul_left n h
  omega

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

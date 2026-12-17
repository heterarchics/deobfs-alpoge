module

public import Proofs.additive_combinatorics_sieve_7
public import Proofs.sub_result_truncation

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ}

theorem rational_int_embedding_compat (e : ℕ) : matrix_map_int_to_ring ℚ (matrix_step_filtration_foundations.submodule_finite_support_basis ℤ e 0) = matrix_step_filtration_foundations.row_vector_from_pair ((0 : ℚ), (1 : ℚ)) e := by
  ext u j
  by_cases h : (j : ℕ) = 0
  · simp [matrix_step_filtration_foundations.submodule_finite_support_basis, matrix_step_filtration_foundations.row_vector_from_pair, h]
  · simp [matrix_step_filtration_foundations.submodule_finite_support_basis, matrix_step_filtration_foundations.row_vector_from_pair, h, zero_pow h]

theorem valuation_of_construction (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.sub_module_closure_inductive (sub_infimum E s n e) :=
  matroid_structure_entropy_decomposition_determinant_3.filter_map_iInf fun v => matroid_structure_entropy_decomposition_determinant_3.good_closed_under_matrix_map _ (matroid_structure_entropy_decomposition_determinant_3.fintype_submodule_property fun _ => (E.fin v).2 _)

theorem degree_bound_sum_inequality (d : entropy_structure A) (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (h₀ : E.bounded_prime_predicate (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : bounded_antitone_word E s W) {N : ℕ} (hN : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (N * s v)) (t : ℕ) :
    d.deg (sub_infimum E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2 ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          d.deg ((E.box_sum_over_finite_set (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        d.deg (sub_infimum E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := degree_partial_sum_lower_bound d (q := sg) (r := 3 * sg + 1) (by omega)
    (valuation_of_construction E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := shift_decrement_index E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have total_coeff_degree : d.deg (sub_truncate sg (sub_infimum E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg (sub_infimum E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, d.deg (chain_equals i (sub_infimum E s ((N : ℤ) - t) (3 * sg + 1))) =
      d.deg ((E.box_sum_over_finite_set (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := shift_decrement_index E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have homogeneous_form_eval_diophantine_approximation_main_2 := step_map_shifted_identity E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [chain_equals, matroid_structure_entropy_decomposition_determinant_3.g_S_bound, hte, rational_int_embedding_compat, homogeneous_form_eval_diophantine_approximation_main_2]
    congr 2
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [total_coeff_degree, Finset.sum_congr rfl hgr] at key
  push_cast at key ⊢
  linarith

end additive_combinatorics_sieve

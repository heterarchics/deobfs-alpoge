module
public import Proofs.pad_reindex_submodule
public import Proofs.sub_step_coefficient_truncation
public import Proofs.step_map_submodule_identity
public import Proofs.sub_infimum_valuation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace submodule_step_entropy_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

theorem degree_bound_sum_inequality {c : ℝ}
    (hG : ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.sub_module_closure_inductive G →
      h.normalized_degree G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
        ∑ i ∈ Finset.range q, h.normalized_degree (chain_equals h i G) + h.normalized_degree (sub_truncate h q G))
    (E : h.matrix_family_structure k) (h₀ : E.bounded_prime_predicate (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.antitone_word_structure E s W)
    {N : ℕ} (hN : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (N * s v)) (t : ℕ) :
    h.normalized_degree (sub_infimum E s ((N : ℤ) - t) (3 * ∑ v, s v + 1)) -
        c * (((3 * ∑ v, s v + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * ∑ v, s v + 1) : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range (∑ v, s v),
          h.normalized_degree ((E.box_sum_over_finite_set (0, 1)).step ((((N : ℤ) - t - 3) * (∑ v, s v : ℕ) + i : ℤ) : ℝ)) +
        h.normalized_degree (sub_infimum E s ((N : ℤ) - t) (2 * ∑ v, s v + 1)) := by
  set sg := ∑ v, s v with hsg
  have key := hG (r := 3 * sg + 1) (q := sg) (by omega) (valuation_of_construction E s ((N : ℤ) - t) (3 * sg + 1))
  have htail := shift_decrement_index E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := sg) (by omega)
  have h3 : 3 * sg + 1 - sg = 2 * sg + 1 := by omega
  have total_coeff_degree : h.normalized_degree (sub_truncate h sg (sub_infimum E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.normalized_degree (sub_infimum E s ((N : ℤ) - t) (2 * sg + 1)) := by
    rw [htail, h3]
  have hgr : ∀ i ∈ Finset.range sg, h.normalized_degree (chain_equals h i (sub_infimum E s ((N : ℤ) - t) (3 * sg + 1))) =
      h.normalized_degree ((E.box_sum_over_finite_set (0, 1)).step ((((N : ℤ) - t - 3) * (sg : ℕ) + i : ℤ) : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hte := shift_decrement_index E h₀ s ((N : ℤ) - t) (e := 3 * sg + 1) (i := i) (by omega)
    have homogeneous_form_eval_diophantine_approximation_main_2 := step_map_shifted_identity E h₀ hW hN t (e := 3 * sg + 1 - i) (by omega)
    simp only [chain_equals, hte, toF_eq_identity, homogeneous_form_eval_diophantine_approximation_main_2]
    congr 3
    simp only [← hsg]
    push_cast [Nat.cast_sub (show i ≤ 3 * sg + 1 by omega)]
    ring
  rw [total_coeff_degree, Finset.sum_congr rfl hgr] at key
  exact key

end submodule_step_entropy_bounds
end additive_combinatorics_sieve.Field

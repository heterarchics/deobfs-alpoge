module
public import Proofs.composite_approximation

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.zmod_equidistribution_main

theorem upper_bound_one_truncation_defect_and_composite_approximation_3 {t lam : ℝ} (ht : 0 < t) (main_result_with_hypotheses_padic_matrix_lie_algebra : t ≤ lam) (μ : ℝ) : defect_term t lam μ ≤ 1 := by
  unfold defect_term
  have hl : 0 < lam := ht.trans_le main_result_with_hypotheses_padic_matrix_lie_algebra
  rcases le_or_gt 0 μ with hμ | hμ
  · have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have hinv : 1 / lam ≤ 1 / t := one_div_le_one_div_of_le ht main_result_with_hypotheses_padic_matrix_lie_algebra
    have hm : μ * (1 / t) ≤ μ * (1 / lam) := mul_le_mul_of_nonpos_left hinv hμ.le
    have e1 : μ / t = μ * (1 / t) := by ring
    have e2 : 2 * μ / lam = 2 * (μ * (1 / lam)) := by ring
    linarith

private theorem log_difference_lower_bound_truncation_defect_and_composite_approximation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 1 - a / b ≤ Real.log b - Real.log a := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h
  exact h

private theorem sum_subunit_bound {t lam μ μ' : ℝ} (ht : 0 < t) (hl : 0 < lam) (hμ : 0 < μ) (hle : μ ≤ μ') :
    max (defect_term t lam μ') 0 - max (defect_term t lam μ) 0 ≤ 2 * (Real.log μ' - Real.log μ) := by
  have hμ' : 0 < μ' := hμ.trans_le hle
  have hL : 0 ≤ Real.log μ' - Real.log μ := sub_nonneg.2 (Real.log_le_log hμ hle)
  have exists_orthogonal_nilpotent_element : min 1 (μ' / t) - min 1 (μ / t) ≤ Real.log μ' - Real.log μ := by
    rcases le_or_gt t μ with htμ | htμ
    · have h1 : min 1 (μ / t) = 1 := min_eq_left ((one_le_div ht).2 htμ)
      have h2 : min 1 (μ' / t) ≤ 1 := min_le_left _ _
      linarith
    · have hμt : min 1 (μ / t) = μ / t := min_eq_right ((div_le_one ht).2 htμ.le)
      set b := min t μ' with hb
      have corollary_Q : 0 < b := lt_min ht hμ'
      have hbt : b ≤ t := min_le_left _ _
      have min_le_right_2 : b ≤ μ' := min_le_right _ _
      have mu_factor : μ ≤ b := le_min htμ.le hle
      have hbe : min 1 (μ' / t) = b / t := by
        rcases le_total t μ' with h | h
        · rw [min_eq_left ((one_le_div ht).2 h), hb, min_eq_left h, div_self ht.ne']
        · rw [min_eq_right ((div_le_one ht).2 h), hb, min_eq_right h]
      rw [hbe, hμt]
      have ceiling_quotient_formula : b / t - μ / t ≤ 1 - μ / b := by
        rw [← sub_div, one_sub_div corollary_Q.ne']
        exact div_le_div_of_nonneg_left (sub_nonneg.2 mu_factor) corollary_Q hbt
      have degree_formula_local_embedding_approximation := log_difference_lower_bound_truncation_defect_and_composite_approximation hμ corollary_Q
      have unit_shift_lemma : Real.log b ≤ Real.log μ' := Real.log_le_log corollary_Q min_le_right_2
      linarith
  have hg : defect_term t lam μ' - defect_term t lam μ ≤ 2 * (min 1 (μ' / t) - min 1 (μ / t)) - 2 * (μ' - μ) / lam := by
    unfold defect_term; ring_nf; linarith
  have hm := max_sub_max_le_max (defect_term t lam μ') 0 (defect_term t lam μ) 0
  rw [sub_zero] at hm
  have hq : 0 ≤ 2 * (μ' - μ) / lam := div_nonneg (by linarith) hl.le
  have h1 : defect_term t lam μ' - defect_term t lam μ ≤ 2 * (Real.log μ' - Real.log μ) := by linarith
  exact hm.trans (max_le h1 (by linarith))

private theorem max_reverse_upper {t lam μ μ' : ℝ} (ht : 0 < t) (hl : 0 < lam) (hμ : 0 < μ) (hle : μ ≤ μ') :
    max (defect_term t lam μ) 0 - max (defect_term t lam μ') 0 ≤ 2 * (Real.log μ' - Real.log μ) := by
  have hμ' : 0 < μ' := hμ.trans_le hle
  have hL : 0 ≤ Real.log μ' - Real.log μ := sub_nonneg.2 (Real.log_le_log hμ hle)
  rcases le_or_gt (defect_term t lam μ) 0 with hg | hg
  · rw [max_eq_right hg]
    have : 0 ≤ max (defect_term t lam μ') 0 := le_max_right _ _
    linarith
  rw [max_eq_left hg.le]
  have h_nat_degree_bound : min 1 (μ / t) ≤ min 1 (μ' / t) := min_le_min_left _ (div_le_div_of_nonneg_right hle ht.le)
  have hdiff : defect_term t lam μ - defect_term t lam μ' ≤ 2 * (μ' - μ) / lam := by
    have e : 2 * (μ' - μ) / lam = 2 * μ' / lam - 2 * μ / lam := by ring
    unfold defect_term
    linarith
  have htop : defect_term t lam μ ≤ 1 - 2 * μ / lam := by
    unfold defect_term
    have : min 1 (μ / t) ≤ 1 := min_le_left _ _
    linarith
  have h_deriv_on_ratfunc : defect_term t lam μ' ≤ max (defect_term t lam μ') 0 := le_max_left _ _
  have h_max_ne_zero : 0 ≤ max (defect_term t lam μ') 0 := le_max_right _ _
  rcases le_or_gt μ' lam with h_mu_property | h_mu_property
  · have ceiling_quotient_formula : (μ' - μ) / lam ≤ 1 - μ / μ' := by
      rw [one_sub_div hμ'.ne']
      exact div_le_div_of_nonneg_left (by linarith) hμ' h_mu_property
    have degree_formula_local_embedding_approximation := log_difference_lower_bound_truncation_defect_and_composite_approximation hμ hμ'
    have e : 2 * (μ' - μ) / lam = 2 * ((μ' - μ) / lam) := by ring
    linarith
  · have degree_formula_local_embedding_approximation := log_difference_lower_bound_truncation_defect_and_composite_approximation hμ hl
    have unit_shift_lemma : Real.log lam ≤ Real.log μ' := Real.log_le_log hl h_mu_property.le
    have e : 2 * μ / lam = 2 * (μ / lam) := by ring
    have hs : 0 ≤ μ / lam := div_nonneg hμ.le hl.le
    linarith

theorem max_lipschitz_log {t lam : ℝ} (ht : 0 < t) (main_result_with_hypotheses_padic_matrix_lie_algebra : t ≤ lam) {μ μ' : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ') :
    |max (defect_term t lam μ) 0 - max (defect_term t lam μ') 0| ≤ 2 * |Real.log μ - Real.log μ'| := by
  have hl : 0 < lam := ht.trans_le main_result_with_hypotheses_padic_matrix_lie_algebra
  wlog hle : μ ≤ μ' generalizing μ μ'
  · rw [abs_sub_comm, abs_sub_comm (Real.log μ)]
    exact this hμ' hμ (not_le.1 hle).le
  have hL : Real.log μ ≤ Real.log μ' := Real.log_le_log hμ hle
  rw [abs_sub_comm (Real.log μ), abs_of_nonneg (sub_nonneg.2 hL), abs_le]
  constructor
  · have := sum_subunit_bound ht hl hμ hle
    linarith
  · exact max_reverse_upper ht hl hμ hle

end additive_combinatorics_sieve.zmod_equidistribution_main

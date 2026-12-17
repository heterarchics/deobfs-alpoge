module

public import Proofs.weierstrass_valuation_chord

@[expose] public section

namespace valuation_height_bounds_3

open Real

private lemma neg_log_max_eq_min_neg_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -log (max x y) = min (-log x) (-log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (neg_le_neg (log_le_log hx h))]
  · rw [max_eq_left h, min_eq_left (neg_le_neg (log_le_log hy h))]

private lemma neg_log_min_eq_max_neg_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -log (min x y) = max (-log x) (-log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg (log_le_log hx h))]
  · rw [min_eq_right h, max_eq_right (neg_le_neg (log_le_log hy h))]

private lemma neg_log_min_div_max_eq_abs_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    -log (min x y / max x y) = |-log x - -log y| := by
  rw [log_div (lt_min hx hy).ne' (lt_max_of_lt_left hx).ne', neg_sub, ← neg_neg (log (max x y)),
    neg_log_max_eq_min_neg_log hx hy, ← neg_neg (log (min x y)), neg_log_min_eq_max_neg_log hx hy, sub_neg_eq_add,
    neg_add_eq_sub, max_sub_min_eq_abs']

private lemma neg_log_max_product_ratio {x y β : ℝ} (hx : 0 < x) (hy : 0 < y) (hβ : 0 < β) :
    -log (max (x * y) (β / (x * y))) = min (-log x + -log y) (-log β - (-log x + -log y)) := by
  have hxy := mul_pos hx hy
  rw [neg_log_max_eq_min_neg_log hxy (div_pos hβ hxy), log_div hβ.ne' hxy.ne', log_mul hx.ne' hy.ne']
  congr 1 <;> ring

theorem additive_implies_multiplicative_unconditional : additive_implies_multiplicative := by
  intro h_deriv_bound_4 β p f hβ one_le_exp_beta hp hp3 rational_in_zmultiples_implies_zero hfp homogeneous_poly_eval_bound_galois_valuation_analytic_structure analyticity_hyp
  have support_subset_s : 0 < √β := sqrt_pos.mpr hβ
  have hf : ∀ k, 0 < f k := fun k => support_subset_s.trans_le (homogeneous_poly_eval_bound_galois_valuation_analytic_structure k).1
  have h_log_card_bound_2 : log √β = log β / 2 := log_sqrt hβ.le
  have hn : 0 < -log β := neg_pos.mpr (log_neg hβ one_le_exp_beta)
  have hi : ∀ k, ({-log (f (k + 2)), -log (f k)} : Multiset ℝ) =
      {|-log (f (k + 1)) - -log (f 1)|, min (-log (f (k + 1)) + -log (f 1))
        (-log β - (-log (f (k + 1)) + -log (f 1)))} := by
    intro k
    have h := congrArg (Multiset.map fun x => -log x) (analyticity_hyp k)
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at h
    rwa [neg_log_min_div_max_eq_abs_diff (hf _) (hf _), neg_log_max_product_ratio (hf _) (hf _) hβ] at h
  have h1 : -log (f 1) ≤ -log β / 2 := by
    have := log_le_log support_subset_s (homogeneous_poly_eval_bound_galois_valuation_analytic_structure 1).1
    linarith
  rcases h_deriv_bound_4 (-log β) p (fun k => -log (f k)) hn hp hp3 (by simp [rational_in_zmultiples_implies_zero]) (by simp [hfp])
      (neg_nonneg.mpr (log_nonpos (hf 1).le (homogeneous_poly_eval_bound_galois_valuation_analytic_structure 1).2)) h1 hi with h | ⟨hpos, hsum⟩
  · left
    intro k
    rw [← exp_log (hf k), neg_eq_zero.mp (h k), exp_zero]
  · right
    refine ⟨fun k hk => ?_, ?_⟩
    · obtain ⟨transition_matrix_existence, main_result_q_submodule_and_formal_series⟩ := hpos k hk
      refine ⟨(log_lt_log_iff support_subset_s (hf k)).mp (by linarith), ?_⟩
      exact (log_neg_iff (hf k)).mp (by linarith)
    · have H_product_rule : 0 < ∏ k ∈ Finset.Ico 1 p, f k := Finset.prod_pos fun k _ => hf k
      refine log_injOn_pos (Set.mem_Ioi.mpr (pow_pos H_product_rule _))
        (Set.mem_Ioi.mpr (pow_pos hβ _)) ?_
      have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
      rw [log_pow, log_pow, log_prod fun k _ => (hf k).ne', Nat.cast_sub hp1]
      rw [Finset.sum_neg_distrib] at hsum
      push_cast
      linear_combination -hsum

end valuation_height_bounds_3

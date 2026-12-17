import Mathlib
import Proofs.ten_var_poly_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.adic_absolute_value_bounds

open MvPolynomial elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

lemma fin_lt_prefix_equals_main_inequality (z : ℕ) (w : Fin 10) (h : w.val + 1 = z) : fin_lt_prefix_10 z = fin_le_prefix w := by
  apply Finset.ext; intro i
  simp only [fin_lt_prefix_10, fin_le_prefix, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega

lemma aeval_column_op_eval {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] (η : Fin 10 → slash_automatic_continuation_factor) (w : Fin 10) (c : Fin 10 → ℕ)
    (j : Fin 10) :
    aeval η (minus_endomorphism w c j) = if j < w then η j - (c j : slash_automatic_continuation_factor) * η w else η j := by
  unfold minus_endomorphism
  split_ifs <;> simp

lemma derivation_sum_distributes_adic_absolute_value_bounds {slash_automatic_continuation_factor : Type} [Field slash_automatic_continuation_factor] [CharZero slash_automatic_continuation_factor] (d0 : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (s : Finset (Fin 10))
    (a : Fin 10 → slash_automatic_continuation_factor) (d : Fin 10 → Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor) (x : slash_automatic_continuation_factor) :
    (d0 + ∑ i ∈ s, a i • d i) x = d0 x + ∑ i ∈ s, a i * d i x := by
  classical
  rw [Derivation.add_apply]
  congr 1
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

end elliptic_torsion_conjecture.X.adic_absolute_value_bounds

namespace elliptic_torsion_conjecture.X

open MvPolynomial elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

theorem derivation_nonvanishing_main (witness_exists_5 : finite_rational_points_property) (h1b : substitution_degree_bounds) (cayley_cont_result : unique_derivation_existence_field_extension_existence_3_2) : derivation_nonvanishing_valuation_height_main_2 := by
  intro F _ _ z δ ξ m slash_automatic_continuation_factor _ _ η hG w hw l d hd hex theta_nonvanishing_bound vars_subset_s total_coeff_degree
  classical
  have quadratic_form_bound_by_rank := adic_absolute_value_bounds.fin_lt_prefix_equals_main_inequality z w hw
  have valuation_bound_submodule : theta_nonvanishing_bound ≠ 0 := by
    rintro rfl; simp at total_coeff_degree
  have hpre : d w l ≠ 0 ∨ ∃ i, i < w ∧ d i l ≠ 0 := by
    obtain ⟨i, hi, zero_set_degree_bound_degree_bounds_and_linear_dependence⟩ := hex
    by_cases h_eq_case : i = w
    · left; rw [← h_eq_case]; exact zero_set_degree_bound_degree_bounds_and_linear_dependence
    · right
      refine ⟨i, ?_, zero_set_degree_bound_degree_bounds_and_linear_dependence⟩
      rcases lt_or_gt_of_ne h_eq_case with h | h
      · exact h
      · exfalso; rw [Fin.lt_def] at h; omega
  obtain ⟨c, hcb, hc0, kernel_nonzero, hlead⟩ :=
    witness_exists_5 10 w theta_nonvanishing_bound valuation_bound_submodule (quadratic_form_bound_by_rank ▸ vars_subset_s) slash_automatic_continuation_factor (d w l) (fun i => d i l) hpre
  refine ⟨c, hcb, hc0, ⟨hlead, ?_⟩, ?_⟩
  · rw [(h1b 10 w c (theta_nonvanishing_bound.totalDegree + 1) hcb theta_nonvanishing_bound).1]; exact total_coeff_degree
  intro d' hd'
  set s : Finset (Fin 10) := Finset.univ.filter (fun i => i < w) with hs
  set D : Derivation ℚ slash_automatic_continuation_factor slash_automatic_continuation_factor := d w + ∑ i ∈ s, (c i : slash_automatic_continuation_factor) • d i with hD
  have hwz : w.val < z := by omega
  have d_eta_eq_one : d' (η w) = 1 := by
    have := hd' w hwz
    dsimp only at this
    rw [adic_absolute_value_bounds.aeval_column_op_eval, if_neg (lt_irrefl w), if_pos rfl] at this
    exact this
  have h_log_height_bound_16 : ∀ j : Fin 10, j.val < z → d' (η j) = D (η j) := by
    intro j hj
    rw [hD, adic_absolute_value_bounds.derivation_sum_distributes_adic_absolute_value_bounds]
    by_cases h_nilpotent_3 : j = w
    · subst h_nilpotent_3
      rw [d_eta_eq_one, hd j hj j hj, if_pos rfl]
      rw [Finset.sum_eq_zero]
      · simp
      intro i hi
      rw [hs, Finset.mem_filter] at hi
      rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (ne_of_gt hi.2), mul_zero]
    · have h_j_lt_w : j < w := by
        rcases lt_or_gt_of_ne h_nilpotent_3 with h | h
        · exact h
        · exfalso; rw [Fin.lt_def] at h; omega
      have h1 := hd' j hj
      dsimp only at h1
      rw [adic_absolute_value_bounds.aeval_column_op_eval, if_pos h_j_lt_w, if_neg h_nilpotent_3, map_sub, Derivation.leibniz,
        d_eta_eq_one, smul_eq_mul, mul_one] at h1
      have hcj : d' ((c j : slash_automatic_continuation_factor)) = 0 := by
        have : ((c j : slash_automatic_continuation_factor)) = algebraMap ℚ slash_automatic_continuation_factor (c j : ℚ) := by simp
        rw [this, Derivation.map_algebraMap]
      rw [hcj, smul_zero, add_zero, sub_eq_zero] at h1
      rw [h1, hd w hwz j hj, if_neg h_nilpotent_3, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [hd j hj j hj, if_pos rfl, mul_one]
      · intro i hi hij
        rw [hs, Finset.mem_filter] at hi
        rw [hd i (by rw [Fin.lt_def] at hi; omega) j hj, if_neg (Ne.symm hij), mul_zero]
      · intro hj'; exfalso; apply hj'; rw [hs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h_j_lt_w⟩
  have hE : integer_symplectic_pairing z η (d w + (d' - D)) w := by
    intro j hj
    rw [Derivation.add_apply, Derivation.sub_apply, h_log_height_bound_16 j hj, sub_self, add_zero]
    exact hd w hwz j hj
  obtain ⟨d0, _, huniq⟩ := cayley_cont_result F slash_automatic_continuation_factor z δ ξ m η hG w hwz
  have e1 := huniq _ hE
  have e2 := huniq _ (hd w hwz)
  have h_finrank_pos_5 : d' = D := by
    have : d w + (d' - D) = d w := e1.trans e2.symm
    have h0 : d' - D = 0 := by
      have := congrArg (fun e => e - d w) this
      simpa using this
    exact sub_eq_zero.mp h0
  rw [h_finrank_pos_5, hD, adic_absolute_value_bounds.derivation_sum_distributes_adic_absolute_value_bounds]
  convert kernel_nonzero using 2
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

end elliptic_torsion_conjecture.X

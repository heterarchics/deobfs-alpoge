module
public import Proofs.det_one_matrix_counting

@[expose] public section

namespace gauss_sum_counting_bounds

theorem matrix_entry_sum_bound {p : ℕ} (g : Matrix (Fin 2) (Fin 2) (ZMod p)) (hg : g.det = 1)
    (hc₀ : IsUnit (g 1 0)) {T : ℕ} (s : Finset ℕ)
    (hs : ∀ c ∈ s, 2 ≤ c ∧ c ≤ T ∧ (c : ZMod p) = g 1 0) :
    ∑ c ∈ s, count_coprime_pairs_mod_p p c (g 0 0) (g 1 1) ≤ fiber_card p g T := by
  classical
  unfold fiber_card count_coprime_pairs_mod_p
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun x => ![![(x.2.1 : ℤ), ((x.2.1 * x.2.2 - 1) / x.1 : ℕ)], ![(x.1 : ℤ), (x.2.2 : ℤ)]]) ?_ ?_
  · rintro ⟨c, a, d⟩ hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨hcs, ⟨ha, hd⟩, infimum_related_value, hypotheses_imply_all_satisfying, htd⟩ := hx
    obtain ⟨norm_inv_two_complex_le_one, h_case, hcg⟩ := hs c hcs
    have block_sign_matrix : 1 ≤ a * d := by
      rcases Nat.eq_zero_or_pos (a * d) with h | h
      · rw [h] at infimum_related_value
        have h1 := (Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp infimum_related_value
        have h2 := Nat.le_of_dvd Nat.one_pos h1
        omega
      · exact h
    have hdvd : c ∣ a * d - 1 := (Nat.modEq_iff_dvd' block_sign_matrix).mp infimum_related_value.symm
    set b := (a * d - 1) / c with hb
    have hcb : c * b = a * d - 1 := Nat.mul_div_cancel' hdvd
    have hbc : b < c := by
      by_contra h
      have h1 : c * c ≤ c * b := Nat.mul_le_mul_left c (Nat.le_of_not_lt h)
      have h2 : a * d < c * c := Nat.mul_lt_mul'' ha hd
      omega
    have h_in_span_3 : (b : ZMod p) = g 0 1 := by
      have h1 : ((c * b : ℕ) : ZMod p) = ((a * d - 1 : ℕ) : ZMod p) := by rw [hcb]
      push_cast [Nat.cast_sub block_sign_matrix] at h1
      rw [hcg, hypotheses_imply_all_satisfying, htd] at h1
      have det_bound_divisibility := hg
      rw [Matrix.det_fin_two] at det_bound_divisibility
      apply hc₀.mul_left_cancel
      rw [h1, ← det_bound_divisibility]
      ring
    have h_b_in_ideal : ((c * b : ℕ) : ℤ) = ((a * d - 1 : ℕ) : ℤ) := by rw [hcb]
    push_cast [Nat.cast_sub block_sign_matrix] at h_b_in_ideal
    beta_reduce
    rw [← hb, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Fintype.mem_piFinset.mpr fun j => ?_, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      fin_cases i <;> fin_cases j <;> simp <;> omega
    · change Matrix.det !![(a : ℤ), (b : ℤ); (c : ℤ), (d : ℤ)] = 1
      rw [Matrix.det_fin_two_of]
      linarith
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hypotheses_imply_all_satisfying, htd, hcg, h_in_span_3]
  · rintro ⟨c, a, d⟩ _ ⟨c', a', d'⟩ _ h
    have eval_sum_result := congrFun (congrFun h 1) 0
    have h_val_bound_13 := congrFun (congrFun h 0) 0
    have hd_one_one := congrFun (congrFun h 1) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at eval_sum_result h_val_bound_13 hd_one_one
    subst eval_sum_result h_val_bound_13 hd_one_one
    rfl

end gauss_sum_counting_bounds

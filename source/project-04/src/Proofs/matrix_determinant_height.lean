import Mathlib
import Proofs.determinant_valuation_bound
import Proofs.place_valuation_weight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

namespace X

lemma integrable_step_integral_formula {L : Type} [Field L] {r : ℕ} (v : AbsoluteValue L ℝ)
    (M : Matrix (Fin r) (Fin r) L) : log_matrix_defect v M = filtration_submodule_set v M := rfl

lemma log_factorial_le_r_log_r (r : ℕ) : Real.log (r.factorial : ℝ) ≤ r * Real.log r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    simp
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos r)
      (by exact_mod_cast Nat.factorial_le_pow r)

lemma two_log_absval_le_two_bound {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) :
    2 * Real.log (bounding_sequence v r) ≤ 2 * compatible_valuation_family_structure.ev_join_meet_defect v r := by
  by_cases fatou_component : IsNonarchimedean ⇑v
  · simp [bounding_sequence, compatible_valuation_family_structure.ev_join_meet_defect, fatou_component]
  · have h1 : bounding_sequence v r = (r.factorial : ℝ) * (r : ℝ) ^ r := by simp [bounding_sequence, fatou_component]
    have h2 : compatible_valuation_family_structure.ev_join_meet_defect v r = 2 * r * Real.log r := by simp [compatible_valuation_family_structure.ev_join_meet_defect, fatou_component]
    rw [h1, h2]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp
    · have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
      have hp : (0 : ℝ) < (r : ℝ) ^ r := pow_pos (by exact_mod_cast h) r
      rw [Real.log_mul hf.ne' hp.ne', Real.log_pow]
      have := log_factorial_le_r_log_r r
      linarith

theorem matrix_subunitary_factorization_valuation_height_main : compatible_valuation_family_structure.matrix_modular_reduction_p_adic := by
  intro L _ v r r' S hS
  obtain ⟨g, hg, det_bound_divisibility, hle⟩ := height_comparison_framework.matrix_modular_reduction_p_adic v S (Fintype.linearIndependent_iff.mpr fun d hd => by
    have hSd : S.mulVec d = 0 := by
      funext l
      have h := congrFun hd l
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h
    exact fun i => congrFun (hS d hSd) i)
  exact ⟨⟨g, hg⟩, det_bound_divisibility, hle⟩

theorem matrix_log_ratio_bound_valuation_height_main : compatible_valuation_family_structure.valuation_dependent_determinant := by
  intro L _ v r r' M M' S T la la' a a' hM hM' hT bounded_lie_approx hm_intro_var ha hla h_le_result
  have h := log_ratio_bound_via v M M' S T la la' a a' hM hM' hT bounded_lie_approx hm_intro_var ha hla h_le_result
  have hk := two_log_absval_le_two_bound v r
  rw [integrable_step_integral_formula, integrable_step_integral_formula]
  linarith

theorem place_wise_matrix_height_bound_valuation_height_main : compatible_valuation_family_structure.place_wise_height_bound := by
  intro L _ _ r M hM
  obtain ⟨h1, h2⟩ := height_comparison_framework.place_wise_height_bound M hM
  have hl := log_factorial_le_r_log_r r
  have hn : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hl hn
  simp only [Fintype.card_fin] at h1 h2
  refine ⟨fun S => ?_, fun v => ?_⟩
  · have h := h1 S
    simp only [integrable_step_integral_formula]
    linarith
  · have h := h2 v
    rw [integrable_step_integral_formula]
    linarith

theorem submodule_log_ratio_bound_matrix_determinant_height_bounds : compatible_valuation_family_structure.zeta_theta_valuation_subring := by
  intro L valuation_ring_structure ι _ _ V V' g Z Z' h_exp_v_ge_one hg h_transform_inv_cancel
  obtain ⟨z, z', c, hz, hz', hd, hd', H⟩ := height_comparison_framework.zeta_theta_valuation_subring V V' g Z Z' h_exp_v_ge_one hg h_transform_inv_cancel
  refine ⟨z, z', c, hz, hz', hd, hd', fun v s t a a' hst ht ha hla h_le_result => ?_⟩
  have h := H v s t a a' hst ht ha hla h_le_result
  have hk := two_log_absval_le_two_bound v (rank_in_subset V Z)
  rw [integrable_step_integral_formula, integrable_step_integral_formula]
  linarith

end X

end height_comparison_framework

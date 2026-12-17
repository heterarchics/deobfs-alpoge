module
public import Proofs.periodic_auxiliary_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

open Real

namespace main_hypothesis_bundle_set_b

private lemma period_pair_first_period_nonzero (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private lemma odd_of_sequence (l : ℝ) (T : ℕ) : Odd (frequency_count l T) := by
  unfold frequency_count
  exact odd_two_mul_add_one _

private lemma exponential_bound_for_period (Λ : PeriodPair) (p T a : ℕ) (l : ℝ) (hp : 0 < p) (ha : a ≤ T)
    (hω : ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100)) :
    (p : ℝ) * (a + 1) * decay_factor_period_pair_main_theorem p T l ≤ Real.exp (-l ^ 2) * ‖Λ.ω₁‖ := by
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (period_pair_first_period_nonzero Λ)
  have h_has_fderiv_3 : (0 : ℝ) < p := by exact_mod_cast hp
  have hE : 0 < Real.exp (l / 100) := Real.exp_pos _
  have hr : 0 < Real.exp (-l ^ 2) := Real.exp_pos _
  have h_17 : (a : ℝ) + 1 ≤ T + 1 := by gcongr
  have hT : (0 : ℝ) < T + 1 := by positivity
  have hinv : 1 ≤ ‖Λ.ω₁‖ * Real.exp (l / 100) := by
    rw [inv_le_iff_one_le_mul₀ hw] at hω
    rwa [mul_comm] at hω
  unfold decay_factor_period_pair_main_theorem
  rw [show (p : ℝ) * (a + 1) * (Real.exp (-l ^ 2) / (p * (T + 1) * Real.exp (l / 100))) =
      Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) / Real.exp (l / 100) by
    field_simp]
  rw [div_le_iff₀ hE]
  have hq : ((a : ℝ) + 1) / (T + 1) ≤ 1 := by rw [div_le_one hT]; exact h_17
  calc Real.exp (-l ^ 2) * ((a + 1) / (T + 1)) ≤ Real.exp (-l ^ 2) * 1 := by gcongr
    _ ≤ Real.exp (-l ^ 2) * (‖Λ.ω₁‖ * Real.exp (l / 100)) := by gcongr
    _ = Real.exp (-l ^ 2) * ‖Λ.ω₁‖ * Real.exp (l / 100) := by ring

end main_hypothesis_bundle_set_b

open main_hypothesis_bundle_set_b in
theorem period_pair_main_result_proof : main_hypothesis_bundle_set_b := by
  intro b_eq_sum_a_z_val h_intro_var_34 h_last_intro_3 h_tower_param h_root_intro p _ Λ N T l S S' G G' c hp3 hodd hl h_main_bound hω intertwining_structured_decomposition_partition_3 hT h_cd_positive hN hG hG' hc hcb prime_avoid_divisibility a ha k hk
  have hw : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (period_pair_first_period_nonzero Λ)
  obtain ⟨hrn, lead_neq_r, h_frobenius_lifting⟩ := h_root_intro p N T l ‖Λ.ω₁‖ hp3 hl hw hω intertwining_structured_decomposition_partition_3 hT h_cd_positive hN
  have l_ne_one : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hY : (1 : ℝ) ≤ l ^ 7 := one_le_pow₀ l_ne_one
  have analytic_approx : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ l_ne_one) hT
    exact_mod_cast this
  have h_inverse_bound_2 : 1 / (8 * l) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have h_r_le_r_pow4 : Real.exp (-l ^ 2) ≤ 1 / 4 := lead_neq_r.trans h_inverse_bound_2
  have norm_inv_two_real_le_one : Real.exp (-l ^ 2) ≤ 1 / 2 := h_r_le_r_pow4.trans (by norm_num)
  have hn₁ : 1 ≤ frequency_count l T := by unfold frequency_count; omega
  have hbounds := h_intro_var_34 p Λ l (l ^ 7) (N * 2 ^ T * Real.exp l) S S' G G' c (by positivity) hG hG' hc hcb
  obtain ⟨hA1, hA2, theta_in_nonunits⟩ := hbounds
  have group_morphism_eq_of_hom_eq := b_eq_sum_a_z_val (bilinear_combination_of_functions G G' c) (l ^ 7) (error_bound_expression_period_pair_main_theorem p N T l ‖Λ.ω₁‖)
    (Real.exp (-(3 * l ^ 2 * T))) (Real.exp (-l ^ 2)) (frequency_count l T) (2 * T)
    (odd_of_sequence l T) hY (by omega) (Real.exp_pos _) norm_inv_two_real_le_one hA1 hA2
    (fun t s ht hs => ⟨(theta_in_nonunits t s ht hs).1, by
      refine (theta_in_nonunits t s ht hs).2.trans ?_
      unfold error_bound_expression_period_pair_main_theorem; linarith⟩)
    (fun i hi j hj => by simpa using prime_avoid_divisibility i hi j hj)
  have hσ : (0 : ℝ) < (8 * l) ^ (-(12 * l * l ^ 7)) := Real.rpow_pos_of_pos (by linarith) _
  have hR : 0 < decay_factor_period_pair_main_theorem p T l := by unfold decay_factor_period_pair_main_theorem; positivity
  have h_sum_eq_8 := h_tower_param p Λ c S S' (bilinear_combination_of_functions G G' c) a k (frequency_count l T) (Real.exp (-l ^ 2))
    (decay_factor_period_pair_main_theorem p T l) (total_error_bound_period_pair_main_theorem p N T l ‖Λ.ω₁‖) ((8 * l) ^ (-(12 * l * l ^ 7)))
    hodd h_main_bound hn₁ hR hσ hrn h_r_le_r_pow4 (exponential_bound_for_period Λ p T a l (by omega) ha hω)
    (fun t ht => ⟨hG.2.1 t (ht.trans lead_neq_r), hG'.2.1 t (ht.trans lead_neq_r)⟩)
    (fun t s ht hs => by simpa [total_error_bound_period_pair_main_theorem] using group_morphism_eq_of_hom_eq t s ht hs)
    (fun t s ht height_one_spectrum_of_maximal => h_last_intro_3 p Λ l (l ^ 7) S S' G G' c t s hodd h_main_bound (by positivity) hG hG' ht height_one_spectrum_of_maximal)
  exact h_sum_eq_8.trans_lt (h_frobenius_lifting k hk)

end valuation_height_bounds_4.main_result_and_hypothesis_chain.period_pair_main_theorem

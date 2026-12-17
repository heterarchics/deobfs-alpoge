import Mathlib
import Proofs.fundamental_domain_modular

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P.exponential_theta_surjectivity_bounds

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem complex_root_existence {t : ℂ} (ht : t ≠ 0) {M : ℕ} (hM : M ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (htc : ‖t‖ < c ^ M) : ∃ s : ℂ, s ^ M = t ∧ s ≠ 0 ∧ ‖s‖ < c := by
  refine ⟨t ^ ((M : ℂ)⁻¹), Complex.cpow_nat_inv_pow t hM, ?_, ?_⟩
  · intro h
    apply ht
    rw [← Complex.cpow_nat_inv_pow t hM, h, zero_pow hM]
  · by_contra h
    push_neg at h
    have h2 := pow_le_pow_left₀ hc h M
    rw [← norm_pow, Complex.cpow_nat_inv_pow t hM] at h2
    linarith

theorem is_match_at {product_triple_le : ℝ} (hρ : 0 < product_triple_le) {M : ℕ} (hM : M ≠ 0) (Y : ℝ) {t : ℂ} (ht : t ≠ 0)
    (htc : ‖t‖ < (product_triple_le * Real.exp (-2 * Real.pi * Y)) ^ M) :
    ∃ u : ℂ, ((product_triple_le : ℂ) * exp_decay_factor u) ^ M = t ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ Y < u.im := by
  obtain ⟨s, hs, hs0, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := complex_root_existence ht hM (by positivity) htc
  have h_teichmuller_mem : (product_triple_le : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hq : s / product_triple_le ≠ 0 := div_ne_zero hs0 h_teichmuller_mem
  obtain ⟨u, hu, preimage_in_domain, h_deriv, hasFDeriv_im_of_hasDerivAt⟩ := theta_preimage_in_fundamental_domain hq
  refine ⟨u, ?_, preimage_in_domain, h_deriv, ?_⟩
  · rw [hu, mul_div_cancel₀ _ h_teichmuller_mem, hs]
  · rw [hasFDeriv_im_of_hasDerivAt]
    have h1 : ‖s / product_triple_le‖ < Real.exp (-2 * Real.pi * Y) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_iff₀ hρ, mul_comm]
      exact eval2_homogeneous_scaling_compatible_embedding_lifting
    have h2 : Real.log ‖s / product_triple_le‖ < -2 * Real.pi * Y := by
      rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hq)]
      exact h1
    rw [lt_div_iff₀ (by positivity)]
    linarith

theorem scaled_power_norm_bound_exponential_theta_surjectivity_bounds {product_triple_le : ℝ} (h0 : 0 < product_triple_le) (h1 : product_triple_le ≤ 1) {M : ℕ} (hM : M ≠ 0) {q : ℂ}
    (hq : ‖q‖ ≤ 1) : ‖((product_triple_le : ℂ) * q) ^ M‖ ≤ product_triple_le := by
  have hn : ‖(product_triple_le : ℂ) * q‖ ≤ product_triple_le := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    calc product_triple_le * ‖q‖ ≤ product_triple_le * 1 := mul_le_mul_of_nonneg_left hq h0.le
      _ = product_triple_le := mul_one _
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (hn.trans h1) hM).trans hn

theorem analytic_at_point_in_upper_half_plane {z0 : ℂ} (norm_nonneg_z : z0 ∈ bounded_coefficient_condition_bounded_growth_radical) : AnalyticAt ℂ (fun t => upper_half_part (z0 + t)) 0 := by
  have h : AnalyticAt ℂ upper_half_part (z0 + 0) := by
    rw [add_zero]
    exact abc_analytic_foundation.J.bad_event_condition_holds.1.1.analyticAt (abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_open_abc_covering_taylor.mem_nhds norm_nonneg_z)
  exact h.comp (analyticAt_const.add analyticAt_id)

theorem ball_subset_upper_half_plane_abc_polynomial_construction {z0 : ℂ} {r : ℝ} (hr : r ≤ z0.im) : ball z0 r ⊆ bounded_coefficient_condition_bounded_growth_radical := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have h := Complex.abs_im_le_norm (w - z0)
  rw [Complex.sub_im] at h
  show 0 < w.im
  linarith [neg_abs_le (w.im - z0.im)]

theorem analytic_continuation_property_exponential_theta_surjectivity_bounds {z0 : ℂ} (norm_nonneg_z : z0 ∈ bounded_coefficient_condition_bounded_growth_radical) :
    number_field_height_bounds_2 (analytic_germ_fundamentals.germ_of_analytic_at_zero (fun t => upper_half_part (z0 + t)) (analytic_at_point_in_upper_half_plane norm_nonneg_z)) 1 := by
  intro p hp homogeneous_form_eval_diophantine_approximation_main_2
  have hfA := analytic_germ_fundamentals.germ_of_analytic_eq_near_zero (fun t => upper_half_part (z0 + t)) (analytic_at_point_in_upper_half_plane norm_nonneg_z)
  have hf1 : of_Over_pair (1 : main_hypotheses_bundle_automorphic_transfer_framework_2) =ᶠ[𝓝 0] 1 := expansion_respects_coeq _ _ rfl
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (upper_half_part (z0 + t)) = 0 := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, hfA, hf1] with t h1 h2 h3
    have h2' : of_Over_pair (analytic_germ_fundamentals.germ_of_analytic_at_zero (fun t => upper_half_part (z0 + t)) (analytic_at_point_in_upper_half_plane norm_nonneg_z)) t =
      upper_half_part (z0 + t) := h2
    have h_g3_fixed : of_Over_pair (1 : main_hypotheses_bundle_automorphic_transfer_framework_2) t = 1 := h3
    rw [h2', h_g3_fixed] at h1
    simpa using h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h2
  have hr : 0 < min ε z0.im := lt_min hε norm_nonneg_z
  refine j1_image_of_open_set_infinite abc_analytic_foundation.J.bad_event_condition_holds isOpen_ball (ball_subset_upper_half_plane_abc_polynomial_construction (min_le_right _ _))
    ⟨z0, mem_ball_self hr⟩ ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨w, hw, rfl⟩
  have h := hb (show dist (w - z0) 0 < ε by
    rw [dist_zero_right, ← dist_eq_norm]
    exact lt_of_lt_of_le hw (min_le_left _ _))
  rw [add_sub_cancel] at h
  exact h

theorem left_identity_one (w : ℂ) : gamma_order_equiv 1 w = w := by simp [gamma_order_equiv]

theorem property_implication_exponential_theta_surjectivity_bounds (h_j_fund_dom : j_invariant_fundamental_domain) : local_parametrization_near_finite_point := by
  classical
  intro n V i hi z0 norm_nonneg_z
  have hJ1 := abc_analytic_foundation.J.bad_event_condition_holds
  set A := analytic_germ_fundamentals.germ_of_analytic_at_zero (fun t => upper_half_part (z0 + t)) (analytic_at_point_in_upper_half_plane norm_nonneg_z) with ha_def_2
  obtain ⟨M, combined_construction_result, -, construction_bound⟩ := index_type_constructor h_j_fund_dom V i hi A 1 (analytic_continuation_property_exponential_theta_surjectivity_bounds norm_nonneg_z)
  have omega1_relation : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hfA := analytic_germ_fundamentals.germ_of_analytic_eq_near_zero (fun t => upper_half_part (z0 + t)) (analytic_at_point_in_upper_half_plane norm_nonneg_z)
  have hf1 : of_Over_pair (1 : main_hypotheses_bundle_automorphic_transfer_framework_2) =ᶠ[𝓝 0] 1 := expansion_respects_coeq _ _ rfl
  obtain ⟨h_radius_3, epsilon_minus_one_mem, hb1⟩ := Metric.eventually_nhds_iff.mp (hfA.and hf1)
  obtain ⟨homogeneous_valuation_norm_bounds, -, h_bound_plus_kappa⟩ := exp_neg_two_pi_y_small (lt_min one_pos (half_pos norm_nonneg_z))
  set one_le_y_x := max combined_construction_result homogeneous_valuation_norm_bounds with h_param_ge_one_2
  set product_triple_le := Real.exp (-2 * Real.pi * one_le_y_x) with exp_neg_two_pi
  have rho_cont_diff : product_triple_le < min 1 (z0.im / 2) := h_bound_plus_kappa one_le_y_x (le_max_right _ _)
  have h_delta_bound_3 : 0 < product_triple_le := Real.exp_pos _
  have h_le_one : product_triple_le ≤ 1 := (lt_of_lt_of_le rho_cont_diff (min_le_left _ _)).le
  have h_lt_half_im : product_triple_le < z0.im / 2 := lt_of_lt_of_le rho_cont_diff (min_le_right _ _)
  set h_quotient_injective_2 : ℂ → ℂ := fun q => z0 + ((product_triple_le : ℂ) * q) ^ (M : ℕ) with h_monic_map
  have h_phi_4 : DifferentiableOn ℂ h_quotient_injective_2 (ball 0 1) :=
    ((differentiable_const _).add (((differentiable_const _).mul differentiable_id).pow _)).differentiableOn
  have P_holds_for_algebra_map : ∀ q ∈ ball (0 : ℂ) 1, ‖((product_triple_le : ℂ) * q) ^ (M : ℕ)‖ ≤ product_triple_le := fun q hq =>
    scaled_power_norm_bound_exponential_theta_surjectivity_bounds h_delta_bound_3 h_le_one omega1_relation (by rw [mem_ball, dist_zero_right] at hq; exact hq.le)
  obtain ⟨shifted_basis_orthogonal, h_first_moment, h_third_component_11⟩ := construction_bound one_le_y_x (le_max_left _ _) 0 h_quotient_injective_2 h_phi_4
    ⟨‖z0‖ + 1, fun q hq => (norm_add_le _ _).trans (by linarith [P_holds_for_algebra_map q hq])⟩
    ⟨z0.im / 2, half_pos norm_nonneg_z, fun q hq => by
      have h1 := Complex.abs_im_le_norm (((product_triple_le : ℂ) * q) ^ (M : ℕ))
      have h2 := neg_abs_le (((product_triple_le : ℂ) * q) ^ (M : ℕ)).im
      simp only [h_monic_map, Complex.add_im]
      linarith [P_holds_for_algebra_map q hq]⟩
  obtain ⟨tau_membership_condition, h_stabilizes_eventually⟩ := j1_membership_stabilizes_eventually hJ1 shifted_basis_orthogonal V.G
  set false_side_finset := max tau_membership_condition 1 with h_finset_def
  set ρ := min h_radius_3 ((product_triple_le * Real.exp (-2 * Real.pi * false_side_finset)) ^ (M : ℕ)) with h_rho_def_2
  have rho_pos : 0 < ρ := lt_min epsilon_minus_one_mem (by positivity)
  have h_theta_bound : ρ ≤ (product_triple_le * Real.exp (-2 * Real.pi * false_side_finset)) ^ (M : ℕ) := min_le_right _ _
  have theta_matrix_eq : ∀ β ∈ shifted_basis_orthogonal, ∀ u : ℂ, β.β u i = z0 + ((product_triple_le : ℂ) * exp_decay_factor u) ^ (M : ℕ) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := h_first_moment β hβ
    simp [analytic_data_structure.β, he, hφ, h_monic_map]
  have h_theta_surj_bounded : ∀ β ∈ shifted_basis_orthogonal, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ bounded_coefficient_condition_bounded_growth_radical, β.β u i = w := by
    intro β hβ w hw0 hw
    obtain ⟨u, hu, -, -, hasFDeriv_im_of_hasDerivAt⟩ := is_match_at h_delta_bound_3 omega1_relation false_side_finset (norm_pos_iff.mp hw0) (lt_of_lt_of_le hw h_theta_bound)
    refine ⟨u, show 0 < u.im by linarith [le_max_right tau_membership_condition 1], ?_⟩
    rw [theta_matrix_eq β hβ u, hu]
    ring
  have over_field : ∀ β ∈ shifted_basis_orthogonal, ∀ u : ℂ, false_side_finset ≤ u.im → componentwise_lift (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine j1_over_relation V β i (fun k hk => ?_) ?_ (h_stabilizes_eventually β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := h_first_moment β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [analytic_data_structure.β, he, hw]⟩
    · let U : Set ℂ := ball z0 ρ ∩ {z0}ᶜ
      have hUo : IsOpen U := isOpen_ball.inter isOpen_compl_singleton
      have split_witness : U ⊆ bounded_coefficient_condition_bounded_growth_radical := fun w hw => ball_subset_upper_half_plane_abc_polynomial_construction (r := ρ) (by
        have h1 : (product_triple_le * Real.exp (-2 * Real.pi * false_side_finset)) ^ (M : ℕ) ≤ product_triple_le * Real.exp (-2 * Real.pi * false_side_finset) :=
          pow_le_of_le_one (by positivity) (by
            have : Real.exp (-2 * Real.pi * false_side_finset) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              nlinarith [Real.pi_pos, le_max_right tau_membership_condition 1]
            nlinarith) omega1_relation
        have h2 : product_triple_le * Real.exp (-2 * Real.pi * false_side_finset) ≤ product_triple_le := by
          have : Real.exp (-2 * Real.pi * false_side_finset) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [Real.pi_pos, le_max_right tau_membership_condition 1]
          nlinarith
        linarith) hw.1
      have hUne : U.Nonempty := by
        refine ⟨z0 + ((ρ / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (half_pos rho_pos)]
          linarith
        · intro h
          have h' : ((ρ / 2 : ℝ) : ℂ) = 0 := by
            have := congrArg (fun x => x - z0) (Set.mem_singleton_iff.mp h)
            simpa using this
          have : ρ / 2 = 0 := by exact_mod_cast h'
          linarith
      refine (j1_image_of_open_set_infinite hJ1 hUo split_witness hUne).mono (Set.image_mono ?_)
      intro w hw
      have hw1 : ‖w - z0‖ < ρ := by rw [← dist_eq_norm]; exact hw.1
      have hw0 : 0 < ‖w - z0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2)
      obtain ⟨u, hu, h_lattice_mem_2⟩ := h_theta_surj_bounded β hβ w hw0 hw1
      exact ⟨u, hu, h_lattice_mem_2⟩
  refine ⟨ρ, rho_pos, ↑(shifted_basis_orthogonal.filter (fun β => Over β V)), Finset.finite_toSet _,
    fun β hβ => (Finset.mem_filter.mp hβ).2, ?_, fun β hβ => h_theta_surj_bounded β (Finset.mem_filter.mp hβ).1⟩
  intro z hz hV h_bound_23 hzi
  obtain ⟨u, hu, preimage_in_domain, h_deriv, hasFDeriv_im_of_hasDerivAt⟩ :=
    is_match_at h_delta_bound_3 omega1_relation false_side_finset (norm_pos_iff.mp h_bound_23) (lt_of_lt_of_le hzi h_theta_bound)
  have h_u_in_r : u ∈ R := ⟨preimage_in_domain, h_deriv, by linarith [le_max_right tau_membership_condition 1]⟩
  have hu0 : 0 < u.im := by linarith [le_max_right tau_membership_condition 1]
  have hq : exp_decay_factor (u + Complex.I * one_le_y_x) ^ (M : ℕ) = z i - z0 := by rw [theta_shift_by_imaginary, ← exp_neg_two_pi, hu]
  have ht : dist (z i - z0) 0 < h_radius_3 := by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hzi (min_le_left _ _)
  obtain ⟨hA1, hB1⟩ := hb1 ht
  have lift_seq_eq_upper : of_Over_pair A (z i - z0) = upper_half_part (z0 + (z i - z0)) := hA1
  have h_lift_seq_eq_limit : of_Over_pair (1 : main_hypotheses_bundle_automorphic_transfer_framework_2) (z i - z0) = 1 := hB1
  obtain ⟨β, hβ, hg⟩ := h_third_component_11 z hz hV u hu0 (by rw [hq, h_lift_seq_eq_limit]; exact one_ne_zero)
    (by rw [hq, lift_seq_eq_upper, h_lift_seq_eq_limit, div_one, add_sub_cancel])
  choose g hg' using hg
  let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then 1 else g k h
  have logheight_eq_finrank_ratio : z = multiplicative_action_instance γ (β.β u) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [multiplicative_action_instance, γ, dif_pos rfl, left_identity_one]
      rw [theta_matrix_eq β hβ u, hu]
      ring
    · simp only [multiplicative_action_instance, γ, dif_neg hk]
      exact hg' k hk
  have h_lift_in_v : componentwise_lift (β.β u) ∈ V.V := by
    rw [← product_j_invariant hJ1 γ (fun k => beta_maps_upper_half_plane β hu0 k), ← logheight_eq_finrank_ratio]
    exact hV
  refine ⟨β, Finset.mem_filter.mpr ⟨hβ, over_field β hβ u hasFDeriv_im_of_hasDerivAt.le h_lift_in_v⟩, u, h_u_in_r, γ, by simp [γ], logheight_eq_finrank_ratio⟩

end

end abc_analytic_foundation.P.exponential_theta_surjectivity_bounds

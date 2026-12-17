import Mathlib
import Proofs.complex_root_analytic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P.exponential_theta_surjectivity_bounds

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem j_invariant_integer_shift (x : ℂ) (k : ℤ) : e_anticommutation (x - k) = e_anticommutation x := by
  unfold e_anticommutation
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x - k) =
      2 * Real.pi * Complex.I * x + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem T_power_action_on_upper_half_plane (k : ℤ) {w : ℂ} (hw : w ∈ upper_half_plane_abc_analytic_foundation) : F_gl_action_compat (ModularGroup.T ^ k) w = w + k := by
  have h := sl2z_action_compat_coe (ModularGroup.T ^ k) ⟨w, hw⟩
  rw [ModularGroup.coe_T_zpow_smul_eq] at h
  exact h

theorem complex_decomposition_identity (M : ℕ+) (parameter_y_at_least_one : ℝ) (w : ℂ) (a : ℝ) (ha : a * M = w.re) :
    (M : ℂ) * (((a : ℝ) : ℂ) + Complex.I * ((w.im / M - parameter_y_at_least_one : ℝ) : ℂ)) +
      Complex.I * ((M : ℂ) * parameter_y_at_least_one) = w := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast PNat.ne_zero M
  apply Complex.ext
  · simp
    linarith [mul_comm a (M : ℝ)]
  · simp
    field_simp
    ring

theorem nondegenerate_pair_at_one : number_field_height_bounds_2 1 (analytic_germ_fundamentals.germ_of_analytic_at_zero limit_of_frobenius_twists abc_analytic_foundation.J.bad_event_condition_holds.2.2.2.1) := by
  intro p hp aeval_homogeneous_scaling_independence_valuation
  have hJ1 := abc_analytic_foundation.J.bad_event_condition_holds
  obtain ⟨covering_property_fast_growing_bounds_algebraic, C, log_height_nonneg_5⟩ := hJ1.2.2.2.2.2
  have hfB := analytic_germ_fundamentals.germ_of_analytic_eq_near_zero limit_of_frobenius_twists hJ1.2.2.2.1
  have hf1 : fin_succ_is_type_fn (1 : computable_with_exp_bound) =ᶠ[𝓝 0] 1 := expansion_respects_coeq _ _ rfl
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (aeval_homogeneous_scaling_independence_valuation.and (hfB.and hf1))
  obtain ⟨parameter_norm_bound, norm_bound_witness, h_norm_bound_31⟩ := q_parameter_norm_bound hε
  set Y' := max (max parameter_norm_bound covering_property_fast_growing_bounds_algebraic) 0 with hY'
  have bounded_integral_power_and_root : ∀ z : ℂ, Y' < z.im → p.eval (upper_half_part z) = 0 := by
    intro z hz
    have h1 : parameter_norm_bound ≤ z.im := by linarith [le_max_left parameter_norm_bound covering_property_fast_growing_bounds_algebraic, le_max_left (max parameter_norm_bound covering_property_fast_growing_bounds_algebraic) 0]
    have h2 : covering_property_fast_growing_bounds_algebraic ≤ z.im := by linarith [le_max_right parameter_norm_bound covering_property_fast_growing_bounds_algebraic, le_max_left (max parameter_norm_bound covering_property_fast_growing_bounds_algebraic) 0]
    obtain ⟨hn, hB, h_coeff_eq_13⟩ := hb (show dist (e_anticommutation z) 0 < ε by rw [dist_zero_right]; exact h_norm_bound_31 z h1)
    have hB' : fin_succ_is_type_fn (analytic_germ_fundamentals.germ_of_analytic_at_zero limit_of_frobenius_twists hJ1.2.2.2.1) (e_anticommutation z) = limit_of_frobenius_twists (e_anticommutation z) := hB
    have lift_seq_one : fin_succ_is_type_fn (1 : computable_with_exp_bound) (e_anticommutation z) = 1 := h_coeff_eq_13
    have hj := (log_height_nonneg_5 z h2).1
    have kernel_nonzero : limit_of_frobenius_twists (e_anticommutation z) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    have hn2 : ¬(fin_succ_is_type_fn (analytic_germ_fundamentals.germ_of_analytic_at_zero limit_of_frobenius_twists hJ1.2.2.2.1) (e_anticommutation z) ≠ 0 ∧
        p.eval (fin_succ_is_type_fn (1 : computable_with_exp_bound) (e_anticommutation z) / fin_succ_is_type_fn (analytic_germ_fundamentals.germ_of_analytic_at_zero limit_of_frobenius_twists hJ1.2.2.2.1) (e_anticommutation z)) ≠ 0) := hn
    rw [hB', lift_seq_one] at hn2
    have complex_sign_to_zmod2 : 1 / limit_of_frobenius_twists (e_anticommutation z) = upper_half_part z := by
      rw [one_div]
      exact (eq_inv_of_mul_eq_one_left hj).symm
    rw [complex_sign_to_zmod2] at hn2
    by_contra hc
    exact hn2 ⟨kernel_nonzero, hc⟩
  have hUo : IsOpen {z : ℂ | Y' < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have split_witness : {z : ℂ | Y' < z.im} ⊆ upper_half_plane_abc_analytic_foundation := fun z hz => by
    show 0 < z.im
    have : (0 : ℝ) ≤ Y' := le_max_right _ _
    exact lt_of_le_of_lt this hz
  have hUne : ({z : ℂ | Y' < z.im}).Nonempty := ⟨Complex.I * ((Y' + 1 : ℝ) : ℂ), by simp⟩
  refine j1_image_of_open_set_infinite hJ1 hUo split_witness hUne ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact bounded_integral_power_and_root z hz

theorem place_cokernel_vanishes_from_j_invariant_fundamental_domain (h_j_fund_dom : j_invariant_fundamental_domain) : local_parametrization_near_cusp := by
  classical
  intro n V i hi
  have hJ1 := abc_analytic_foundation.J.bad_event_condition_holds
  obtain ⟨covering_property_fast_growing_bounds_algebraic, C, log_height_nonneg_5⟩ := hJ1.2.2.2.2.2
  set germ_at_zero_2 := analytic_germ_fundamentals.germ_of_analytic_at_zero limit_of_frobenius_twists hJ1.2.2.2.1 with h_germ_at_zero
  obtain ⟨M, combined_construction_result, -, construction_bound⟩ := index_type_constructor h_j_fund_dom V i hi 1 germ_at_zero_2 nondegenerate_pair_at_one
  have omega1_relation : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hMr : (0 : ℝ) < M := by exact_mod_cast PNat.pos M
  have hfB := analytic_germ_fundamentals.germ_of_analytic_eq_near_zero limit_of_frobenius_twists hJ1.2.2.2.1
  have hf1 : fin_succ_is_type_fn (1 : computable_with_exp_bound) =ᶠ[𝓝 0] 1 := expansion_respects_coeq _ _ rfl
  obtain ⟨h_radius_3, epsilon_minus_one_mem, hb1⟩ := Metric.eventually_nhds_iff.mp (hfB.and hf1)
  obtain ⟨parameter_norm_bound, -, h_norm_bound_31⟩ := q_parameter_norm_bound epsilon_minus_one_mem
  set parameter_y_at_least_one := max combined_construction_result 1 with h_param_ge_one_2
  have h_param_ge_one : 1 ≤ parameter_y_at_least_one := le_max_right _ _
  set h_quotient_injective : ℂ → ℂ := fun _ => Complex.I * ((M : ℂ) * parameter_y_at_least_one) with h_monic_map
  have im_eq_m_times_y : ∀ q, (h_quotient_injective q).im = M * parameter_y_at_least_one := fun q => by simp [h_monic_map]
  obtain ⟨theta_matrix_first_moment, h_first_moment, h_third_component_17⟩ := construction_bound parameter_y_at_least_one (le_max_left _ _) M h_quotient_injective (differentiableOn_const _)
    ⟨‖Complex.I * ((M : ℂ) * parameter_y_at_least_one)‖, fun _ _ => le_rfl⟩
    ⟨M * parameter_y_at_least_one, by positivity, fun q _ => (im_eq_m_times_y q).ge⟩
  obtain ⟨tau_membership_condition, h_stabilizes_eventually⟩ := j1_membership_stabilizes_eventually hJ1 theta_matrix_first_moment V.G
  set false_side_finset := max tau_membership_condition 1 with h_finset_def
  have one_le_max : 1 ≤ false_side_finset := le_max_right _ _
  set Y := max (M * (false_side_finset + parameter_y_at_least_one)) (max parameter_norm_bound covering_property_fast_growing_bounds_algebraic) with h_y_def_4
  have theta_matrix_eq : ∀ β ∈ theta_matrix_first_moment, ∀ u : ℂ, β.β u i = (M : ℂ) * u + Complex.I * ((M : ℂ) * parameter_y_at_least_one) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := h_first_moment β hβ
    simp [analytic_data_structure.β, he, hφ, h_monic_map]
  have h_theta_surj_bounded : ∀ β ∈ theta_matrix_first_moment, ∀ w : ℂ, M * parameter_y_at_least_one < w.im → ∃ u ∈ upper_half_plane_abc_analytic_foundation, β.β u i = w := by
    intro β hβ w hw
    refine ⟨((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - parameter_y_at_least_one : ℝ) : ℂ), ?_, ?_⟩
    · show 0 < (((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - parameter_y_at_least_one : ℝ) : ℂ)).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      rw [sub_pos, lt_div_iff₀ hMr]
      linarith
    · rw [theta_matrix_eq β hβ]
      exact complex_decomposition_identity M parameter_y_at_least_one w _ (by field_simp)
  have over_field : ∀ β ∈ theta_matrix_first_moment, ∀ u : ℂ, false_side_finset ≤ u.im → componentwise_lift (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine j1_over_relation V β i (fun k hk => ?_) ?_ (h_stabilizes_eventually β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := h_first_moment β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [analytic_data_structure.β, he, hw]⟩
    · have hUo : IsOpen {w : ℂ | M * parameter_y_at_least_one < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have split_witness : {w : ℂ | M * parameter_y_at_least_one < w.im} ⊆ upper_half_plane_abc_analytic_foundation := fun w hw => by
        show 0 < w.im
        have : (0 : ℝ) ≤ M * parameter_y_at_least_one := by positivity
        exact lt_of_le_of_lt this hw
      have hUne : ({w : ℂ | M * parameter_y_at_least_one < w.im}).Nonempty :=
        ⟨Complex.I * ((M * parameter_y_at_least_one + 1 : ℝ) : ℂ), by simp⟩
      refine (j1_image_of_open_set_infinite hJ1 hUo split_witness hUne).mono (Set.image_mono ?_)
      intro w hw
      obtain ⟨u, hu, h_lattice_mem_2⟩ := h_theta_surj_bounded β hβ w hw
      exact ⟨u, hu, h_lattice_mem_2⟩
  have m_sum_le_y : M * (false_side_finset + parameter_y_at_least_one) ≤ Y := le_max_left _ _
  refine ⟨Y, ↑(theta_matrix_first_moment.filter (fun β => Over β V)), Finset.finite_toSet _, fun β hβ => ?_, ?_,
    fun β hβ w hw => h_theta_surj_bounded β (Finset.mem_filter.mp hβ).1 w ?_⟩
  · obtain ⟨h_card_le_iterate_2, hO⟩ := Finset.mem_filter.mp hβ
    refine ⟨hO, ?_⟩
    rw [(h_first_moment β h_card_le_iterate_2).1]
    exact PNat.pos M
  · intro z hz hV hzi
    have le_im_z_i : covering_property_fast_growing_bounds_algebraic ≤ (z i).im := by linarith [le_max_right parameter_norm_bound covering_property_fast_growing_bounds_algebraic, le_max_right (M * (false_side_finset + parameter_y_at_least_one)) (max parameter_norm_bound covering_property_fast_growing_bounds_algebraic)]
    have h_im_lower_bound_2 : parameter_norm_bound ≤ (z i).im := by linarith [le_max_left parameter_norm_bound covering_property_fast_growing_bounds_algebraic, le_max_right (M * (false_side_finset + parameter_y_at_least_one)) (max parameter_norm_bound covering_property_fast_growing_bounds_algebraic)]
    set x := (z i).re / M with h_x_def
    set ceil_t_pow : ℤ := ⌊x⌋ * ((M : ℕ) : ℤ) with h_ceil_def
    set u : ℂ := ((Int.fract x : ℝ) : ℂ) + Complex.I * (((z i).im / M - parameter_y_at_least_one : ℝ) : ℂ) with hu_def
    have hfr : Int.fract x * M = (z i - ceil_t_pow).re := by
      rw [Complex.sub_re, Complex.intCast_re, h_ceil_def]
      push_cast
      rw [← Int.self_sub_floor, h_x_def]
      field_simp
    have hzu : (M : ℂ) * u + Complex.I * ((M : ℂ) * parameter_y_at_least_one) = z i - ceil_t_pow := by
      have h := complex_decomposition_identity M parameter_y_at_least_one (z i - ceil_t_pow) (Int.fract x) hfr
      rw [Complex.sub_im, Complex.intCast_im, sub_zero] at h
      exact h
    have h_im_eq_3 : u.im = (z i).im / M - parameter_y_at_least_one := by simp [hu_def]
    have false_side_subset : false_side_finset ≤ u.im := by
      rw [h_im_eq_3, le_sub_iff_add_le, le_div_iff₀ hMr]
      linarith
    have hu0 : 0 < u.im := by linarith
    have h_u_in_r : u ∈ R := ⟨by simp [hu_def, Int.fract_nonneg], by
      have h := (Int.fract_lt_one x).le
      simpa [hu_def] using h, by linarith⟩
    have hq : e_anticommutation (u + Complex.I * parameter_y_at_least_one) ^ (M : ℕ) = e_anticommutation (z i) := by
      rw [← j_invariant_integer_shift (z i) ceil_t_pow, ← hzu, ← add_zero ((M : ℂ) * u + _), show
        (M : ℂ) * u + Complex.I * ((M : ℂ) * parameter_y_at_least_one) + 0 = ((M : ℕ) : ℂ) * (u + Complex.I * parameter_y_at_least_one) + 0 by
          push_cast
          ring, exponential_linear_argument_identity]
      simp [e_anticommutation]
    have ht : dist (e_anticommutation (z i)) 0 < h_radius_3 := by
      rw [dist_zero_right]
      exact h_norm_bound_31 _ h_im_lower_bound_2
    obtain ⟨hB1, hd_one_one⟩ := hb1 ht
    have h_lift_seq_eq_limit : fin_succ_is_type_fn germ_at_zero_2 (e_anticommutation (z i)) = limit_of_frobenius_twists (e_anticommutation (z i)) := hB1
    have h_lift_seq_one : fin_succ_is_type_fn (1 : computable_with_exp_bound) (e_anticommutation (z i)) = 1 := hd_one_one
    have hj := (log_height_nonneg_5 (z i) le_im_z_i).1
    have kernel_nonzero : limit_of_frobenius_twists (e_anticommutation (z i)) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    obtain ⟨β, hβ, hg⟩ := h_third_component_17 z hz hV u hu0 (by rw [hq, h_lift_seq_eq_limit]; exact kernel_nonzero)
      (by rw [hq, h_lift_seq_eq_limit, h_lift_seq_one, one_div]; exact eq_inv_of_mul_eq_one_left hj)
    choose g hg' using hg
    let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then ModularGroup.T ^ ceil_t_pow else g k h
    have logheight_eq_finrank_ratio : z = H_det_one γ (β.β u) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [H_det_one, γ, dif_pos rfl]
        rw [T_power_action_on_upper_half_plane ceil_t_pow (beta_maps_upper_half_plane β hu0 _), theta_matrix_eq β hβ u, hzu]
        ring
      · simp only [H_det_one, γ, dif_neg hk]
        exact hg' k hk
    have h_lift_in_v : componentwise_lift (β.β u) ∈ V.V := by
      rw [← product_j_invariant hJ1 γ (fun k => beta_maps_upper_half_plane β hu0 k), ← logheight_eq_finrank_ratio]
      exact hV
    refine ⟨β, Finset.mem_filter.mpr ⟨hβ, over_field β hβ u false_side_subset h_lift_in_v⟩, u, h_u_in_r, γ, ?_, logheight_eq_finrank_ratio⟩
    simp only [γ, dif_pos rfl]
    exact Subgroup.zpow_mem_zpowers _ _
  · have : (0 : ℝ) ≤ M * false_side_finset := by positivity
    nlinarith

end

end abc_analytic_foundation.P.exponential_theta_surjectivity_bounds

namespace abc_analytic_foundation.P

theorem least_value_vanishing_from_lattice_j_correspondence (modular_estimates : strip_domain_existence) : least_value_vanishing :=
  ⟨exponential_theta_surjectivity_bounds.property_implication_exponential_theta_surjectivity_bounds modular_estimates.2.2, exponential_theta_surjectivity_bounds.place_cokernel_vanishes_from_j_invariant_fundamental_domain modular_estimates.2.2⟩

end abc_analytic_foundation.P

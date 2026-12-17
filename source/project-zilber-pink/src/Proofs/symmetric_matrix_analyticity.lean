import Mathlib
import Proofs.theta_series_modular
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric

variable {g : ℕ}

private theorem scalar_mul_determinant_power (M : ℕ) (T : Finset (separating_model_data g M)) (τ τ' : triplet_structure g) (s : ℂ)
    (h : rational_theta_series M τ' = s • rational_theta_series M τ) : Z_F_family M T τ' = s ^ T.card * Z_F_family M T τ := by
  unfold Z_F_family
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

private theorem analytic_on_sym_map (rational_modular_growth : rational_point_modular_growth) (M : ℕ) (c : separating_model_data g M) :
    AnalyticOnNhd ℂ (fun v : upper_triangle_function g => rational_theta_series M (sym v) c) (transcendence_flatness_framework g) :=
  (rational_modular_growth g fun i => ((c i : ℕ) : ℚ) / M).1.1

private theorem analytic_on_sym_determinant (rational_modular_growth : rational_point_modular_growth) (M : ℕ) (T : Finset (separating_model_data g M)) :
    AnalyticOnNhd ℂ (fun v : upper_triangle_function g => Z_F_family M T (sym v)) (transcendence_flatness_framework g) := fun v boolean_component_weight => by
  unfold Z_F_family
  exact Finset.analyticAt_fun_prod T fun c _ => analytic_on_sym_map rational_modular_growth M c v boolean_component_weight

private theorem continuous_on_sym_map (rational_modular_growth : rational_point_modular_growth) (M : ℕ) :
    ContinuousOn (fun v : upper_triangle_function g => rational_theta_series M (sym v)) (transcendence_flatness_framework g) :=
  continuousOn_pi.2 fun c => (analytic_on_sym_map rational_modular_growth M c).continuousOn

private theorem continuous_symmetric_matrix_foundation : Continuous (restrict_upper (g := g)) := by
  unfold restrict_upper
  fun_prop

theorem lifting_from_hypotheses_symmetric_matrix_foundation_2 : lifting_from_hypotheses_symmetric_matrix_foundation_3 := by
  intro a2 loc delta_eq_difference prove_group_action_analyticity h_main_implication rational_modular_growth ad_J_is_idempotent_cubed g M 𝒯 hL c₀ T hT
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
    exact hB.card T hT
  refine ⟨⟨lift_matrix_invariance g M, saturation_set M c₀ T, coordinate_function_symmetric_matrix_foundation M c₀ T, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · have h1 := (analytic_on_sym_map rational_modular_growth M c₀).continuousOn
    have h2 := (analytic_on_sym_determinant rational_modular_growth M T).continuousOn
    have h := (h1.mul h2).isOpen_inter_preimage (h_main_implication g).1 (isOpen_compl_singleton (x := (0 : ℂ)))
    convert h using 1
    ext v
    simp only [saturation_set, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_singleton_iff,
      Pi.mul_apply, mul_ne_zero_iff]
  · intro γ _ v boolean_component_weight
    exact ((delta_eq_difference g).2.2.2 γ v boolean_component_weight.1).1
  · intro γ hγ v boolean_component_weight
    obtain ⟨h_bounded_growth, h0, hχ⟩ := boolean_component_weight
    have hd := (delta_eq_difference g).2.2.2 γ v h_bounded_growth
    have hsym : sym (extend_action γ v) = multiplicative_action_instance γ.1 (sym v) := ((prove_group_action_analyticity g v).2 γ hd.1).2.1
    obtain ⟨s, hs, integrality_under_hasse_derivative_property⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ (sym v) h_bounded_growth
    have hn : rational_theta_series M (sym (extend_action γ v)) = s • rational_theta_series M (sym v) := by rw [hsym, integrality_under_hasse_derivative_property]
    have hχ' := scalar_mul_determinant_power M T _ _ s hn
    have hc0 : rational_theta_series M (sym (extend_action γ v)) c₀ = s * rational_theta_series M (sym v) c₀ := by rw [hn]; rfl
    refine ⟨⟨hd.2.1, ?_, ?_⟩, ?_⟩
    · rw [hc0]; exact mul_ne_zero hs h0
    · rw [hχ']; exact mul_ne_zero (pow_ne_zero _ hs) hχ
    · funext j
      cases j with
      | none =>
        simp only [coordinate_function_symmetric_matrix_foundation, Option.elim, hc0, hχ', hcard]
        rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
      | some c =>
        simp only [coordinate_function_symmetric_matrix_foundation, Option.elim, growth_factor_growth_sequence_moments, hn, Pi.smul_apply, smul_eq_mul]
        rw [mul_div_mul_left _ _ hs]
  · intro v boolean_component_weight
    obtain ⟨h_bounded_growth, h0, hχ⟩ := boolean_component_weight
    rw [analyticAt_pi_iff]
    intro j
    cases j with
    | none =>
      exact ((analytic_on_sym_map rational_modular_growth M c₀ v h_bounded_growth).pow _).div (analytic_on_sym_determinant rational_modular_growth M T v h_bounded_growth) hχ
    | some c =>
      exact (analytic_on_sym_map rational_modular_growth M c v h_bounded_growth).div (analytic_on_sym_map rational_modular_growth M c₀ v h_bounded_growth) h0
  · intro v boolean_component_weight
    obtain ⟨f, hf⟩ := ad_J_is_idempotent_cubed g M 𝒯 hL c₀ v boolean_component_weight.1 boolean_component_weight.2.1
    exact ⟨fun p => some (f p), hf⟩
  · intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
    set R : ℝ := max R₀ 1
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨K₀, symm_implies_g, h_loc_bound, hK₀⟩ := loc g M 𝒯 hL (R ^ (4 ^ g + 1))⁻¹ (by positivity)
    have hS : IsCompact (restrict_upper '' K₀) := h_loc_bound.image continuous_symmetric_matrix_foundation
    have h_bound_17 : restrict_upper '' K₀ ⊆ transcendence_flatness_framework g := by
      rintro _ ⟨τ, hτ, rfl⟩
      show sym (restrict_upper τ) ∈ symm_implies g
      rw [(delta_eq_difference g).1 τ (symm_implies_g hτ)]
      exact symm_implies_g hτ
    let F : upper_triangle_function g → ℝ := fun w => (R * ‖rational_theta_series M (sym w) c₀‖ - ‖rational_theta_series M (sym w)‖) ⊓
      (R * ‖Z_F_family M T (sym w)‖ - ‖rational_theta_series M (sym w) c₀‖ ^ 4 ^ g)
    have hF : ContinuousOn F (transcendence_flatness_framework g) := by
      have h1 := (analytic_on_sym_map rational_modular_growth M c₀).continuousOn
      have h2 := (analytic_on_sym_determinant rational_modular_growth M T).continuousOn
      have h3 := continuous_on_sym_map rational_modular_growth M (g := g)
      exact ContinuousOn.inf ((continuousOn_const.mul h1.norm).sub h3.norm)
        ((continuousOn_const.mul h2.norm).sub (h1.norm.pow _))
    refine ⟨restrict_upper '' K₀ ∩ F ⁻¹' Set.Ici 0, ?_, ?_, ?_⟩
    · rintro w ⟨hw, h_nested_poly_bounded⟩
      have hwH := h_bound_17 hw
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg] at h_nested_poly_bounded
      obtain ⟨hθ, hχ⟩ := h_nested_poly_bounded
      have kernel_nonzero : rational_theta_series M (sym w) ≠ 0 := (a2 g M 𝒯 hL).2.2.2.1 (sym w) hwH
      have h0 : rational_theta_series M (sym w) c₀ ≠ 0 := by
        intro h
        rw [h, norm_zero, mul_zero] at hθ
        exact kernel_nonzero (norm_le_zero_iff.1 hθ)
      refine ⟨hwH, h0, fun h => ?_⟩
      rw [h, norm_zero, mul_zero] at hχ
      have hz : ‖rational_theta_series M (sym w) c₀‖ ^ 4 ^ g = 0 := le_antisymm hχ (by positivity)
      exact h0 (norm_eq_zero.1 ((pow_eq_zero_iff').1 hz).1)
    · exact hS.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed (hF.mono h_bound_17) hS.isClosed isClosed_Ici)
        Set.inter_subset_left
    · intro v boolean_component_weight hxK
      obtain ⟨h_bounded_growth, h0, hχ⟩ := boolean_component_weight
      have hb : ∀ j, ‖coordinate_function_symmetric_matrix_foundation M c₀ T v j‖ ≤ R := fun j =>
        (norm_le_pi_norm _ j).trans ((hR₀ _ hxK).trans (le_max_left _ _))
      have hθ : ‖rational_theta_series M (sym v)‖ ≤ R * ‖rational_theta_series M (sym v) c₀‖ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
        have := hb (some c)
        simp only [coordinate_function_symmetric_matrix_foundation, Option.elim, growth_factor_growth_sequence_moments, norm_div] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 h0)] at this
      have h_chi_property : ‖rational_theta_series M (sym v) c₀‖ ^ 4 ^ g ≤ R * ‖Z_F_family M T (sym v)‖ := by
        have := hb none
        simp only [coordinate_function_symmetric_matrix_foundation, Option.elim, norm_div, norm_pow] at this
        rwa [div_le_iff₀ (norm_pos_iff.2 hχ)] at this
      have hε : (R ^ (4 ^ g + 1))⁻¹ * ‖rational_theta_series M (sym v)‖ ^ 4 ^ g ≤ ‖Z_F_family M T (sym v)‖ := by
        rw [inv_mul_le_iff₀ (by positivity)]
        calc ‖rational_theta_series M (sym v)‖ ^ 4 ^ g ≤ (R * ‖rational_theta_series M (sym v) c₀‖) ^ 4 ^ g :=
              pow_le_pow_left₀ (norm_nonneg _) hθ _
          _ = R ^ 4 ^ g * ‖rational_theta_series M (sym v) c₀‖ ^ 4 ^ g := mul_pow _ _ _
          _ ≤ R ^ 4 ^ g * (R * ‖Z_F_family M T (sym v)‖) :=
              mul_le_mul_of_nonneg_left h_chi_property (by positivity)
          _ = R ^ (4 ^ g + 1) * ‖Z_F_family M T (sym v)‖ := by ring
      obtain ⟨γ, hγ, τ', tau_bound_2, hτ⟩ := hK₀ T hT (sym v) h_bounded_growth hε
      have h_applied_14 := symm_implies_g tau_bound_2
      have hw : sym (restrict_upper τ') = τ' := (delta_eq_difference g).1 τ' h_applied_14
      have hwH : restrict_upper τ' ∈ transcendence_flatness_framework g := by
        show sym (restrict_upper τ') ∈ symm_implies g
        rw [hw]
        exact h_applied_14
      have hact : extend_action γ (restrict_upper τ') = v := by
        unfold extend_action
        rw [hw, ← hτ]
        exact ((delta_eq_difference g).2.1 v).1
      refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
      have hinv : extend_action γ⁻¹ v = restrict_upper τ' := by
        rw [← hact, ← ((delta_eq_difference g).2.2.2 γ (restrict_upper τ') hwH).2.2.2 γ⁻¹, inv_mul_cancel, (delta_eq_difference g).2.2.1 _ hwH]
      rw [hinv]
      obtain ⟨s, hs, integrality_under_hasse_derivative_property⟩ := ((a2 g M 𝒯 hL).1 γ).1 hγ τ' h_applied_14
      rw [← hτ] at integrality_under_hasse_derivative_property
      have hχs := scalar_mul_determinant_power M T _ _ s integrality_under_hasse_derivative_property
      have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
      refine ⟨⟨τ', tau_bound_2, rfl⟩, ?_⟩
      simp only [F, Set.mem_preimage, Set.mem_Ici, le_inf_iff, sub_nonneg]
      rw [hw]
      rw [integrality_under_hasse_derivative_property, norm_smul, Pi.smul_apply, smul_eq_mul, norm_mul] at hθ
      rw [integrality_under_hasse_derivative_property, hχs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_pow, hcard, mul_pow] at h_chi_property
      constructor
      · refine le_of_mul_le_mul_left ?_ hs0
        calc ‖s‖ * ‖rational_theta_series M τ'‖ ≤ R * (‖s‖ * ‖rational_theta_series M τ' c₀‖) := hθ
          _ = ‖s‖ * (R * ‖rational_theta_series M τ' c₀‖) := by ring
      · refine le_of_mul_le_mul_left ?_ (pow_pos hs0 (4 ^ g))
        calc ‖s‖ ^ 4 ^ g * ‖rational_theta_series M τ' c₀‖ ^ 4 ^ g ≤ R * (‖s‖ ^ 4 ^ g * ‖Z_F_family M T τ'‖) := h_chi_property
          _ = ‖s‖ ^ 4 ^ g * (R * ‖Z_F_family M T τ'‖) := by ring

end matrix_quadratic_form_bounds.good_uniformization_hypotheses

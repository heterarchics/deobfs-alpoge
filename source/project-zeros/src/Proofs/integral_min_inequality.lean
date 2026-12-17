module
public import Mathlib

@[expose] public section

namespace additive_combinatorics_sieve

open MeasureTheory

theorem integral_inequality_with_min {f de : ℝ → ℝ} {n β h H P s ϑ : ℝ} (rational_in_zmultiples_implies_zero : ∀ μ, 0 ≤ f μ) (bilinear_form_neg_left : ∀ μ, f μ ≤ n)
    (hfm : Measurable f) (w_choice : ∀ μ < β, f μ = 0) (hf1 : ∀ μ ∈ Set.Ioc h H, f μ = 1)
    (hde : MonotoneOn de (Set.Ioi 0)) (h_rat_between_2 : ∀ μ ∈ Set.Ioc 0 H, 0 ≤ de μ ∧ de μ ≤ μ * f μ) (hβ : 0 < β)
    (h_beta_bounded : β ≤ H) (hh : 0 < h) (conductor_discriminant_bound_height_and_lattice_definitions : h ≤ H) (hP : 2 ≤ P) (h_sum_bound_26 : 4 * H / P ≤ h) (h_threshold_pos : 0 ≤ ϑ)
    (hs : s = de (H / P) ∨ (s = 0 ∧ de (H / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (H / P), de μ / μ) - 4 * n * h / P - ϑ * Real.log (H / β) ≤
      (∫ μ in Set.Ioc (4 * h / P) h, min (μ * f μ) s / μ) + (∫ μ in Set.Ioc h H, min μ s / μ) -
        s * Real.log P := by
  have hP0 : 0 < P := by linarith
  have h_alg_indep_apply : 0 < H := lt_of_lt_of_le hh conductor_discriminant_bound_height_and_lattice_definitions
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := (rational_in_zmultiples_implies_zero 0).trans (bilinear_form_neg_left 0)
  have ht_bound_2 : 0 ≤ ϑ * Real.log (H / β) := mul_nonneg h_threshold_pos (Real.log_nonneg ((one_le_div hβ).2 h_beta_bounded))
  set a := H / P with a_norm_sq
  set b := 4 * h / P with b_def_2
  have ha0 : 0 < a := div_pos h_alg_indep_apply hP0
  have corollary_Q : 0 < b := div_pos (by linarith) hP0
  have inv_k_sq_cancel : 4 * a ≤ h := by
    have := h_sum_bound_26
    rw [mul_div_assoc] at this
    exact this
  have homogeneous_degree : a ≤ h := by linarith
  have hom_component_ne_zero : a ≤ H := le_trans homogeneous_degree conductor_discriminant_bound_height_and_lattice_definitions
  have h_fourth_chosen : 4 ≤ P := by
    have h1 := (div_le_iff₀ hP0).1 h_sum_bound_26
    nlinarith [mul_le_mul_of_nonneg_right conductor_discriminant_bound_height_and_lattice_definitions hP0.le]
  have b_is_homogeneous : b ≤ h := by
    rw [b_def_2, div_le_iff₀ hP0]
    nlinarith
  have hnb : 4 * n * h / P = n * b := by rw [b_def_2]; ring
  have de_bounds : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ ∧ de μ ≤ μ * f μ := fun μ h1 h2 => h_rat_between_2 μ ⟨h1, h2⟩
  have hmono : ∀ μ ν, 0 < μ → μ ≤ ν → de μ ≤ de ν := fun μ ν h1 h2 =>
    hde (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 (h1.trans_le h2)) h2
  have h_size_bound_3 : ∀ μ, 0 < μ → μ ≤ H → de μ / μ ≤ n := by
    intro μ h1 h2
    rw [div_le_iff₀ h1]
    nlinarith [(de_bounds μ h1 h2).2, bilinear_form_neg_left μ]
  have height_nonneg_homogeneous_ideal_membership_4 : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ / μ := fun μ h1 h2 =>
    div_nonneg (de_bounds μ h1 h2).1 h1.le
  have hs0 : 0 ≤ s := by
    rcases hs with h1 | h1
    · rw [h1]; exact (de_bounds a ha0 hom_component_ne_zero).1
    · rw [h1.1]
  have hIq : IntegrableOn (fun μ => de μ / μ) (Set.Ioc 0 H) := by
    refine Integrable.mono' (continuous_const : Continuous fun _ : ℝ => n).integrableOn_Ioc ?_ ?_
    · exact ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hde.mono Set.Ioc_subset_Ioi_self)).div aemeasurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (height_nonneg_homogeneous_ideal_membership_4 μ hμ.1 hμ.2)]
      exact h_size_bound_3 μ hμ.1 hμ.2
  have h_interval_integrable_2 : ∀ u v, 0 ≤ u → u ≤ v → v ≤ H → IntervalIntegrable (fun μ => de μ / μ) volume u v :=
    fun u v hu huv boolean_component_weight => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIq.mono_set (Set.Ioc_subset_Ioc hu boolean_component_weight))
  have hIm : IntegrableOn (fun μ => min (μ * f μ) s / μ) (Set.Ioc b h) := by
    refine Measure.integrableOn_of_bounded (M := n) measure_Ioc_lt_top.ne ?_ ?_
    · exact (((measurable_id.mul hfm).min measurable_const).div measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      have h0 : 0 < μ := corollary_Q.trans hμ.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_min (mul_nonneg h0.le (rational_in_zmultiples_implies_zero μ)) hs0) h0.le),
        div_le_iff₀ h0]
      nlinarith [min_le_left (μ * f μ) s, bilinear_form_neg_left μ]
  have h_support_measurable : ∀ u v, b ≤ u → u ≤ v → v ≤ h →
      IntervalIntegrable (fun μ => min (μ * f μ) s / μ) volume u v :=
    fun u v hu huv boolean_component_weight => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIm.mono_set (Set.Ioc_subset_Ioc hu boolean_component_weight))
  have h_integrable : ∀ c u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable (fun μ => c / μ) volume u v := by
    intro c u v hu huv
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun x hx => ?_)
    rw [Set.uIcc_of_le huv] at hx
    exact (hu.trans_le hx.1).ne'
  have h_intro_var_16 : ∀ c u v : ℝ, 0 < u → u ≤ v → ∫ μ in u..v, c / μ = c * Real.log (v / u) := by
    intro c u v hu huv
    rw [show (fun μ : ℝ => c / μ) = fun μ => c * μ⁻¹ from funext fun μ => div_eq_mul_inv c μ,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hu (hu.trans_le huv)]
  rw [← intervalIntegral.integral_of_le ha0.le, ← intervalIntegral.integral_of_le b_is_homogeneous,
    ← intervalIntegral.integral_of_le conductor_discriminant_bound_height_and_lattice_definitions]
  rcases hs with hsB | ⟨evaluation_property, h_or_case⟩
  ·
    have hsμ : ∀ μ, a ≤ μ → μ ≤ H → s ≤ μ * f μ := fun μ h1 h2 => by
      rw [hsB]; exact (hmono a μ ha0 h1).trans (de_bounds μ (ha0.trans_le h1) h2).2
    have h3 : ∫ μ in h..H, min μ s / μ = s * Real.log (H / h) := by
      rw [← h_intro_var_16 s h H hh conductor_discriminant_bound_height_and_lattice_definitions]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Set.uIoc_of_le conductor_discriminant_bound_height_and_lattice_definitions] at hμ
      have h1 := hsμ μ (homogeneous_degree.trans hμ.1.le) hμ.2
      rw [hf1 μ hμ, mul_one] at h1
      rw [min_eq_right h1]
    rcases le_or_gt b a with hba | hab
    · have matrix_identity_decomposition_theta_function_analytic_deformatio := intervalIntegral.integral_add_adjacent_intervals
        (h_interval_integrable_2 0 b le_rfl corollary_Q.le (hba.trans hom_component_ne_zero)) (h_interval_integrable_2 b a corollary_Q.le hba hom_component_ne_zero)
      have conditional_composition_complexity := intervalIntegral.integral_add_adjacent_intervals
        (h_support_measurable b a le_rfl hba homogeneous_degree) (h_support_measurable a h hba homogeneous_degree le_rfl)
      have norm_bound_implies_degree_bound : ∫ μ in (0 : ℝ)..b, de μ / μ ≤ ∫ μ in (0 : ℝ)..b, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo corollary_Q.le (h_interval_integrable_2 0 b le_rfl corollary_Q.le (hba.trans hom_component_ne_zero))
          intervalIntegrable_const fun μ hμ => h_size_bound_3 μ hμ.1 (hμ.2.le.trans (hba.trans hom_component_ne_zero))
      have norm_bound_with_divisibility : ∫ μ in b..a, de μ / μ ≤ ∫ μ in b..a, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hba (h_interval_integrable_2 b a corollary_Q.le hba hom_component_ne_zero) (h_support_measurable b a le_rfl hba homogeneous_degree)
          fun μ hμ => by
            have h0 : 0 < μ := corollary_Q.trans hμ.1
            refine div_le_div_of_nonneg_right (le_min (de_bounds μ h0 (hμ.2.le.trans hom_component_ne_zero)).2 ?_) h0.le
            rw [hsB]; exact hmono μ a h0 hμ.2.le
      have weight_bound_trilinear_product : ∫ μ in a..h, s / μ ≤ ∫ μ in a..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo homogeneous_degree (h_integrable s a h ha0 homogeneous_degree) (h_support_measurable a h hba homogeneous_degree le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ hμ.1.le (hμ.2.le.trans conductor_discriminant_bound_height_and_lattice_definitions)) le_rfl) (ha0.trans hμ.1).le
      have nonvanishing_log_representation : Real.log (h / a) + Real.log (H / h) = Real.log P := by
        rw [← Real.log_mul (div_pos hh ha0).ne' (div_pos h_alg_indep_apply hh).ne']
        congr 1
        rw [a_norm_sq]
        field_simp
      have hc : ∫ μ in (0 : ℝ)..b, n = b * n := by simp
      rw [h_intro_var_16 s a h ha0 homogeneous_degree] at weight_bound_trilinear_product
      nlinarith [matrix_identity_decomposition_theta_function_analytic_deformatio, conditional_composition_complexity, norm_bound_implies_degree_bound, norm_bound_with_divisibility, weight_bound_trilinear_product, h3, nonvanishing_log_representation, hc, hnb, ht_bound_2]
    · have norm_bound_implies_degree_bound : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ∫ μ in (0 : ℝ)..a, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo ha0.le (h_interval_integrable_2 0 a le_rfl ha0.le hom_component_ne_zero)
          intervalIntegrable_const fun μ hμ => h_size_bound_3 μ hμ.1 (hμ.2.le.trans hom_component_ne_zero)
      have weight_bound_trilinear_product : ∫ μ in b..h, s / μ ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo b_is_homogeneous (h_integrable s b h corollary_Q b_is_homogeneous) (h_support_measurable b h le_rfl b_is_homogeneous le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ (hab.le.trans hμ.1.le) (hμ.2.le.trans conductor_discriminant_bound_height_and_lattice_definitions)) le_rfl) (corollary_Q.trans hμ.1).le
      rw [h_intro_var_16 s b h corollary_Q b_is_homogeneous] at weight_bound_trilinear_product
      have hc : ∫ μ in (0 : ℝ)..a, n = a * n := by simp
      have s_leq_n_mul_a : s ≤ n * a := by
        rw [hsB]; nlinarith [(de_bounds a ha0 hom_component_ne_zero).2, bilinear_form_neg_left a]
      have nonvanishing_log_representation : Real.log (h / b) + Real.log (H / h) = Real.log P - Real.log (b / a) := by
        rw [← Real.log_mul (div_pos hh corollary_Q).ne' (div_pos h_alg_indep_apply hh).ne',
          ← Real.log_div hP0.ne' (div_pos corollary_Q ha0).ne']
        congr 1
        rw [a_norm_sq, b_def_2]
        field_simp
      have hlb : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha0).2 hab.le)
      have ceiling_quotient_formula : s * Real.log (b / a) ≤ (n * a) * Real.log (b / a) := mul_le_mul_of_nonneg_right s_leq_n_mul_a hlb
      have degree_formula_local_embedding_approximation : (n * a) * Real.log (b / a) ≤ (n * a) * (b / a - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos corollary_Q ha0)) (mul_nonneg quadratic_form_real_part_nonnegativity ha0.le)
      have unit_shift_lemma : (n * a) * (b / a - 1) = n * b - n * a := by field_simp
      have group_action_jet_smoothness : s * Real.log (h / b) + s * Real.log (H / h) = s * Real.log P - s * Real.log (b / a) := by
        rw [← mul_add, nonvanishing_log_representation, mul_sub]
      nlinarith [norm_bound_implies_degree_bound, weight_bound_trilinear_product, h3, hc, hnb, ht_bound_2, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, group_action_jet_smoothness]
  ·
    have hR1 : 0 ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
      intervalIntegral.integral_nonneg b_is_homogeneous fun μ hμ => by
        have h0 : 0 < μ := corollary_Q.trans_le hμ.1
        exact div_nonneg (le_min (mul_nonneg h0.le (rational_in_zmultiples_implies_zero μ)) hs0) h0.le
    have valuation_compat : 0 ≤ ∫ μ in h..H, min μ s / μ :=
      intervalIntegral.integral_nonneg conductor_discriminant_bound_height_and_lattice_definitions fun μ hμ => by
        have h0 : 0 < μ := hh.trans_le hμ.1
        exact div_nonneg (le_min h0.le hs0) h0.le
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ u, 0 ≤ u → u ≤ a → u ≤ β → ∫ μ in (0 : ℝ)..u, de μ / μ ≤ 0 := by
      intro u hu hua c_beta_is_unit
      calc ∫ μ in (0 : ℝ)..u, de μ / μ ≤ ∫ μ in (0 : ℝ)..u, (0 : ℝ) :=
            intervalIntegral.integral_mono_on_of_le_Ioo hu (h_interval_integrable_2 0 u le_rfl hu (hua.trans hom_component_ne_zero))
              intervalIntegrable_const fun μ hμ => by
                have h0 : 0 < μ := hμ.1
                have := (de_bounds μ h0 (hμ.2.le.trans (hua.trans hom_component_ne_zero))).2
                rw [w_choice μ (hμ.2.trans_le c_beta_is_unit), mul_zero] at this
                exact div_nonpos_of_nonpos_of_nonneg this h0.le
        _ = 0 := by simp
    have hL : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ϑ * Real.log (H / β) := by
      rcases le_or_gt a β with h_add_pow_bound | inductive_bound
      · exact (house_zero_eq_zero_house_function_and_theta_polynomials a ha0.le le_rfl h_add_pow_bound).trans ht_bound_2
      · have split := intervalIntegral.integral_add_adjacent_intervals
          (h_interval_integrable_2 0 β le_rfl hβ.le (inductive_bound.le.trans hom_component_ne_zero)) (h_interval_integrable_2 β a hβ.le inductive_bound.le hom_component_ne_zero)
        have choice_a_n1_bound : ∫ μ in β..a, de μ / μ ≤ ∫ μ in β..a, ϑ / μ :=
          intervalIntegral.integral_mono_on_of_le_Ioo inductive_bound.le (h_interval_integrable_2 β a hβ.le inductive_bound.le hom_component_ne_zero)
            (h_integrable ϑ β a hβ inductive_bound.le) fun μ hμ => div_le_div_of_nonneg_right
              ((hmono μ a (hβ.trans hμ.1) hμ.2.le).trans h_or_case) (hβ.trans hμ.1).le
        rw [h_intro_var_16 ϑ β a hβ inductive_bound.le] at choice_a_n1_bound
        have nonvanishing_log_representation : Real.log (a / β) ≤ Real.log (H / β) :=
          Real.log_le_log (div_pos ha0 hβ) (div_le_div_of_nonneg_right hom_component_ne_zero hβ.le)
        nlinarith [house_zero_eq_zero_house_function_and_theta_polynomials β hβ.le inductive_bound.le le_rfl, split, choice_a_n1_bound, mul_le_mul_of_nonneg_left nonvanishing_log_representation h_threshold_pos]
    have h4 : 0 ≤ 4 * n * h / P := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) quadratic_form_real_part_nonnegativity) hh.le) hP0.le
    rw [evaluation_property, zero_mul, sub_zero]
    rw [evaluation_property] at hR1 valuation_compat
    linarith

end additive_combinatorics_sieve

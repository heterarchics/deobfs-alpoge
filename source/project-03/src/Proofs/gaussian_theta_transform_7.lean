module
public import Proofs.cone_data_evaluation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial NumberField Height Module height_bound_roth_theorem table_data

private lemma monotone_in_C {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : table_data 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.height_bound_condition_cone_data_arithmetic_conditions C t y) :
    D.height_bound_condition_cone_data_arithmetic_conditions C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, h_b3_prop, b₆, h_b6⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (h_b6 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, cubic_diophantine_bound_for_helper_fn⟩ := h_b3_prop φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (cubic_diophantine_bound_for_helper_fn v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, cubic_diophantine_bound_for_helper_fn⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (cubic_diophantine_bound_for_helper_fn f).trans h₁⟩

private lemma le_mul_of_le_of_le {x c c' j : ℝ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right hc hj)

private lemma eq_log_for_pos_int_gaussian_theta_transformations {n : ℤ} (hn : 0 < n) : bounded_height_framework.negation_vector n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold bounded_height_framework.negation_vector
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma log_bound_gaussian_theta_transformations {x n : ℤ} {c : ℝ} (hn : 0 < n) (hx : |(x : ℝ)| ≤ n * Real.exp c) :
    bounded_height_framework.negation_vector x ≤ Real.log n + max c 0 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp c ≤ Real.exp (max c 0) := Real.exp_le_exp.mpr (le_max_left _ _)
  have he₁ : 1 ≤ Real.exp (max c 0) := Real.one_le_exp (le_max_right _ _)
  unfold bounded_height_framework.negation_vector
  rw [← Real.log_exp (max c 0), ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx.trans (mul_le_mul_of_nonneg_left he (by linarith))

private lemma positive_gaussian_theta_transformations {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < smooth_part_product S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private lemma zero_index_gives_num {𝒞 : Cone} {d₀ d' : ℕ} {X : ℚ} {S : Finset ℕ}
    {ζ : height_bound_roth_theorem 𝒞 d₀ d' → ℤ} (h : bezout_conditions d₀ d' X S ζ) : ζ (inject_fin_six 0) = X.num := by
  obtain ⟨h₁, hc, hX, -⟩ := h
  rw [← hX]
  exact (Rat.num_div_eq_of_coprime h₁ (Int.isCoprime_iff_gcd_eq_one.mp hc)).symm

private def case_split_gaussian_theta_transformations {𝒞 : Cone} {d₀ d' : ℕ} (w_theta_transform h_theta_bound_8 height_bound_fn : height_bound_roth_theorem 𝒞 d₀ d' → ℤ)
    (h_height_fn_2 : Fin 6 → ℤ) : height_bound_roth_theorem 𝒞 d₀ d' → ℤ
  | Sum.inl (true, l) => w_theta_transform (Sum.inl (true, l))
  | Sum.inl (false, l) => h_theta_bound_8 (Sum.inl (false, l))
  | Sum.inr (Sum.inl l) => height_bound_fn (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr i) => h_height_fn_2 i

theorem main_hypothesis_bundle_implies_main_result : cone_height_bound_main_hypothesis_bundle := by
  intro h_intro_10 h_bound_101 h_transpose_eq h_weighted_homog_sum h_bound_23 wronskian_vanishing_membership twisted_period_cond h_intro_60 h_intro_var_57 galois_equivariance w_intro 𝒞 g e d ε hg hε
  refine ⟨⌈2 / ε⌉₊ + 1, fun a ha d₀ d' a' a₀ α => ?_⟩
  obtain ⟨cover_data_lift_frame_transfer, h_module_ext⟩ := h_intro_10 𝒞
  obtain ⟨C₁, hC₁⟩ := h_bound_101 𝒞 g d (max (max (𝒞.k₁ : ℝ) cover_data_lift_frame_transfer) 0) a₀ α
  obtain ⟨C₂, hC₂⟩ := h_transpose_eq 𝒞 g d (max (max (𝒞.k₁ : ℝ) cover_data_lift_frame_transfer) 0) C₁ a₀ α
  obtain ⟨C₃, nd_coeff_result⟩ := h_weighted_homog_sum 𝒞 g d (max (max (𝒞.k₁ : ℝ) cover_data_lift_frame_transfer) 0) (max C₁ C₂) a₀ α
  obtain ⟨c₀, C₄, -, h_transfer_bound⟩ := h_bound_23 𝒞 g d (max (max (𝒞.k₁ : ℝ) cover_data_lift_frame_transfer) 0) (max (max C₁ C₂) C₃) a₀ α
  obtain ⟨C₅, obtain_cover⟩ := wronskian_vanishing_membership 𝒞 g d (max (max (𝒞.k₁ : ℝ) cover_data_lift_frame_transfer) 0) C₄ c₀ a₀ α
  obtain ⟨C₆, h_coord_height_3⟩ := twisted_period_cond 𝒞 g d (max (max (𝒞.k₁ : ℝ) cover_data_lift_frame_transfer) 0) (max C₁ C₄) a₀ α
  obtain ⟨C₇, h_constant⟩ :=
    h_intro_var_57 𝒞 g e d (max (max (𝒞.k₁ : ℝ) cover_data_lift_frame_transfer) 0) (max (max C₁ C₄) (max C₂ C₅)) a₀ α
  obtain ⟨C₈, h_cover_bound⟩ := galois_equivariance 𝒞 g e d (max (max (𝒞.k₁ : ℝ) cover_data_lift_frame_transfer) 0) C₁ c₀ a₀ α
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  obtain ⟨C, hC₀, h_coeff_bound_23, h_c_component, h_c_bound_2, h_c_bound_4, h_bound_c⟩ : ∃ C : ℝ, 0 ≤ C ∧ 2 * |C₂| ≤ C ∧ C₅ ≤ C ∧
      C₆ ≤ C ∧ 2 * |C₇| * (a + a' + 1) + 1 ≤ C ∧ |C₈| * (a + a' + 1) ≤ C := by
    have h₇ : 0 ≤ 2 * |C₇| * (a + a' + 1) + 1 := by positivity
    have h₈ : 0 ≤ |C₈| * (a + a' + 1) := by positivity
    refine ⟨2 * |C₂| + |C₅| + |C₆| + (2 * |C₇| * (a + a' + 1) + 1) + |C₈| * (a + a' + 1),
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg C₂, abs_nonneg C₅, abs_nonneg C₆, le_abs_self C₅, le_abs_self C₆]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ hL hL' hd t y hadj hrel hΔ ht h_zero_condition
  subst hL hL'
  set K : ℝ := max (max (𝒞.k₁ : ℝ) cover_data_lift_frame_transfer) 0 with hK
  have hN : normalized_log_height_gaussian_theta_transformations_2 t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at h_zero_condition
  have left_kernel_of_one_minus_eps : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ normalized_log_height_gaussian_theta_transformations_2 t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have h_nonneg_product_16 : 0 ≤ ((e : ℝ) + ε) * normalized_log_height_gaussian_theta_transformations_2 t := mul_nonneg (by positivity) left_kernel_of_one_minus_eps
  have h_g_delta_bound : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.cone_combined_map t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at h_zero_condition
    linarith
  have h_delta_lower_bound : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (normalized_log_height_gaussian_theta_transformations_2 t + 1) := by
    have h_bound_91 := h_module_ext L L' t y hrel
    rw [mul_div_assoc, ← hN] at h_bound_91
    have h₁ := mul_le_mul_of_nonneg_left h_bound_91 hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * normalized_log_height_gaussian_theta_transformations_2 t + cover_data_lift_frame_transfer) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hch : cover_data_lift_frame_transfer ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right hk left_kernel_of_one_minus_eps]
  have cone_satisfaction_2 : 𝒞.cone_satisfaction d K a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, h_delta_lower_bound⟩
  obtain ⟨D, h_etale_chart, h_param_power_bound, obtain_extra, d_bound, h_cardinality_bound, closure_bound_2, h_last_4⟩ := hC₁ L L' t y cone_satisfaction_2
  obtain ⟨w_theta_transform, diophantine_homogeneity, h_decomp_result, h_c_result⟩ := hC₂ L L' t y D cone_satisfaction_2 h_etale_chart h_param_power_bound obtain_extra d_bound h_cardinality_bound closure_bound_2 h_last_4
  have hn : 0 < w_theta_transform (den true) := diophantine_homogeneity.1
  have m₁₂ : C₁ ≤ max C₁ C₂ := le_max_left _ _
  obtain ⟨S, hSp, pure_shimura_hypothesis, h_s_exists_2⟩ := nd_coeff_result L L' t y D (w_theta_transform (den true)) cone_satisfaction_2 h_etale_chart
    (monotone_in_C m₁₂ h_param_power_bound) (le_mul_of_le_of_le hJ₁ m₁₂ obtain_extra)
    (le_mul_of_le_of_le hJ₁ m₁₂ d_bound) (fun v => le_mul_of_le_of_le hJ₁ m₁₂ (h_cardinality_bound v))
    (le_mul_of_le_of_le hJ₁ m₁₂ closure_bound_2) hn (le_mul_of_le_of_le hJ₁ (le_max_right _ _) h_decomp_result)
  have h_le_max : C₁ ≤ max (max C₁ C₂) C₃ := le_trans m₁₂ (le_max_left _ _)
  obtain ⟨nonvanishing_product_condition_index_type, h_span_eq_germ_submodule, nonvanishing_product_cond, hS₁, hS₂, h_product_condition, h_product_nonvanish, h_extra_result, h_last_component_21⟩ := h_transfer_bound L L' t y D (w_theta_transform (den true)) S cone_satisfaction_2
    h_etale_chart (monotone_in_C h_le_max h_param_power_bound) (fun v => le_mul_of_le_of_le hJ₁ h_le_max (h_cardinality_bound v)) hSp pure_shimura_hypothesis
    (le_mul_of_le_of_le hJ₁ (le_max_right _ _) h_s_exists_2)
  obtain ⟨h_theta_bound_8, term_ligjwb, h_remaining_7, h_obtained_fourth, h_last_component_17⟩ := obtain_cover L L' t y nonvanishing_product_condition_index_type S hSp cone_satisfaction_2 h_span_eq_germ_submodule nonvanishing_product_cond hS₁ hS₂ h_product_nonvanish h_extra_result h_last_component_21
  have hnS : 0 < h_theta_bound_8 (den false) := term_ligjwb.1
  obtain ⟨height_bound_fn, h_nonvanishing_2, nonvanishing_prod⟩ := h_coord_height_3 L L' t y D nonvanishing_product_condition_index_type cone_satisfaction_2 h_etale_chart h_span_eq_germ_submodule
    (le_mul_of_le_of_le hJ₁ (le_max_left _ _) obtain_extra) (le_mul_of_le_of_le hJ₁ (le_max_right _ _) hS₁)
    (le_mul_of_le_of_le hJ₁ (le_max_left _ _) d_bound) (le_mul_of_le_of_le hJ₁ (le_max_right _ _) h_product_condition)
  have m₁ : C₁ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_left _ _)
  have m₄ : C₄ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_left _ _)
  have m₂ : C₂ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_closure_2 : C₅ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨h_x_nonneg, h_nonvanishing_result⟩ := h_constant a a' L L' t y D nonvanishing_product_condition_index_type (w_theta_transform (den true)) (h_theta_bound_8 (den false)) cone_satisfaction_2 h_etale_chart h_span_eq_germ_submodule
    (le_mul_of_le_of_le hJ₁ m₁ d_bound) (le_mul_of_le_of_le hJ₁ m₄ hS₂)
    (le_mul_of_le_of_le hJ₁ m₁ closure_bound_2) (le_mul_of_le_of_le hJ₁ m₄ h_extra_result)
    (le_mul_of_le_of_le hJ₁ m₄ h_product_condition) hn hnS (le_mul_of_le_of_le hJ₁ m₂ h_decomp_result)
    (le_mul_of_le_of_le hJ₁ h_closure_2 h_obtained_fourth)
  obtain ⟨h_height_fn_2, h_rank_bound_5⟩ := h_intro_60 𝒞 (finrank ℚ L) (finrank ℚ L')
    (ratio_quantity D nonvanishing_product_condition_index_type (w_theta_transform (den true)) (h_theta_bound_8 (den false)) g e a a') S h_x_nonneg hSp
  let ζ : height_bound_roth_theorem 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := case_split_gaussian_theta_transformations w_theta_transform h_theta_bound_8 height_bound_fn h_height_fn_2
  obtain ⟨h_product_bound_7, h_second_component_10⟩ := h_rank_bound_5 ζ fun _ => rfl
  have h_zeta_d_ne_zero : D.divisor_data_condition _ _ true t y ζ := diophantine_homogeneity
  have h_divisor_condition : nonvanishing_product_condition_index_type.divisor_data_condition _ _ false t y ζ := term_ligjwb
  have pair_height_cond : pair_height_conditions _ _ D nonvanishing_product_condition_index_type ζ := h_nonvanishing_2
  have h_bezout_condition : bezout_conditions _ _ (ratio_quantity D nonvanishing_product_condition_index_type (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    h_product_bound_7
  obtain ⟨h_aeval_eq_zero, hunit⟩ := w_intro 𝒞 g e d a a' K a₀ α L L' t y D nonvanishing_product_condition_index_type S ζ cone_satisfaction_2 h_etale_chart h_span_eq_germ_submodule h_zeta_d_ne_zero h_divisor_condition pair_height_cond h_bezout_condition
  have hu : ζ (inject_fin_six 2) = (smooth_part_product S (ratio_quantity D nonvanishing_product_condition_index_type (w_theta_transform (den true)) (h_theta_bound_8 (den false))
      g e a a').num : ℤ) := by
    rw [h_product_bound_7.2.2.2.1, zero_index_gives_num h_product_bound_7]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have h₁ : 2 / ε ≤ (a : ℝ) := by
      have := Nat.le_ceil (2 / ε)
      have h₂ : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast ha
      push_cast at h₂
      linarith
    exact (div_le_iff₀ hε).mp h₁
  have ha₀ : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at ha₁; linarith
    · exact h
  have cl_plus_aj_bound := h_cover_bound a a' ha₀ L L' t y D nonvanishing_product_condition_index_type (w_theta_transform (den true)) (h_theta_bound_8 (den false)) S cone_satisfaction_2 h_etale_chart h_param_power_bound hSp pure_shimura_hypothesis
    hn h_span_eq_germ_submodule nonvanishing_product_cond hnS h_remaining_7
  have h_valuation_nonneg : bounded_height_framework.negation_vector (w_theta_transform (den true)) = Real.log (w_theta_transform (den true)) := eq_log_for_pos_int_gaussian_theta_transformations hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have max_c2_le_abs : max C₂ 0 ≤ |C₂| := max_le (le_abs_self _) (abs_nonneg _)
  refine ⟨ζ, h_aeval_eq_zero, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast positive_gaussian_theta_transformations hSp _
  · intro l
    change bounded_height_framework.negation_vector (ζ l) ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1)
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · exact le_mul_of_le_of_le hJ₁ h_c_component (h_last_component_17 _ rfl)
      · have h₁ := log_bound_gaussian_theta_transformations hn (h_c_result (Sum.inl (true, l)) rfl)
        have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₂) hJ₁
        have h₃ := mul_le_mul_of_nonneg_right h_coeff_bound_23 hJ₁
        change bounded_height_framework.negation_vector (w_theta_transform _) ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1)
        linarith [mul_nonneg (abs_nonneg C₂) left_kernel_of_one_minus_eps]
    · exact le_mul_of_le_of_le hJ₁ h_c_bound_2 (nonvanishing_prod l)
    · have h₁ := h_second_component_10 i
      have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₇)
        (mul_nonneg hsum hJ₁)
      have h₃ := mul_le_mul_of_nonneg_right h_c_bound_4 hJ₁
      change bounded_height_framework.negation_vector (h_height_fn_2 i) ≤ C * (normalized_log_height_gaussian_theta_transformations_2 t + 1)
      linarith
  · intro l hl
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [matches_bool_top])
      · have h₁ := log_bound_gaussian_theta_transformations hn (h_c_result (Sum.inl (true, l)) rfl)
        change bounded_height_framework.negation_vector (w_theta_transform _) ≤ bounded_height_framework.negation_vector (w_theta_transform (den true)) + C
        rw [h_valuation_nonneg]
        linarith [abs_nonneg C₂]
    · exact absurd hl (by simp [matches_bool_top])
  · change (a' : ℝ) * bounded_height_framework.negation_vector (w_theta_transform (den true)) + ε * a * (logHeight t / finrank ℚ L) / 2 ≤
      Real.log ((ζ (inject_fin_six 2) : ℤ) : ℝ)
    rw [hu, h_valuation_nonneg, ← hN, Int.cast_natCast]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L') -
      e * normalized_log_height_gaussian_theta_transformations_2 t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * normalized_log_height_gaussian_theta_transformations_2 t + C < Q := by rw [hQ]; linarith
    have block_sign_matrix : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ left_kernel_of_one_minus_eps
    have h₄ := mul_le_mul_of_nonneg_right block_sign_matrix hC₀
    have h₅ := mul_le_mul_of_nonneg_right (le_abs_self C₈) hsum
    linarith

end bounded_height_framework.gaussian_theta_transformations

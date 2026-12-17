module
public import Proofs.smooth_cutoff_kernel_bounds

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory

noncomputable def depth (F t : ℝ → ℝ) (j₀ vr μ : ℝ) : ℝ := μ * max (F (max μ j₀) - t (vr * μ)) 0

variable {σ : Type} [Fintype σ] {r n : σ → ℝ} {F t : σ → ℝ → ℝ} {m c M j₀ vr w a infinite_place_coefficient_data B top : ℝ}

private theorem bounded_measurable_implies_integrable_on_ioc {f : ℝ → ℝ} {b C : ℝ} (hf : Measurable f)
    (hC : ∀ x ∈ Set.Ioc 0 b, |f x| ≤ C) : IntegrableOn f (Set.Ioc 0 b) := by
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa [Real.norm_eq_abs] using hC x hx

private theorem smooth_cutoff_kernel_measurable_additive_combinatorics_sieve_2 : Measurable smooth_cutoff_kernel := by
  unfold smooth_cutoff_kernel
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

private theorem depth_measurable_additive_combinatorics_sieve {F t : ℝ → ℝ} (hF : Measurable F) (ht : Antitone t) (j₀ vr : ℝ) :
    Measurable (depth F t j₀ vr) := by
  unfold depth
  exact measurable_id.mul (((hF.comp (measurable_id.max measurable_const)).sub
    (ht.measurable.comp (measurable_const.mul measurable_id))).max measurable_const)

private theorem integral_substitution {b c : ℝ} (hc : 0 < c) :
    ∫ ν in (0 : ℝ)..b, smooth_cutoff_kernel (ν / c) = c * integrated_cutoff_function (b / c) := by
  rw [intervalIntegral.integral_comp_div (f := smooth_cutoff_kernel) hc.ne', zero_div, smul_eq_mul]
  rfl

structure depth_hypotheses_structure (r n : ℝ) (F t : ℝ → ℝ) (m c M j₀ vr a top : ℝ) : Prop where
  r_lower_bound_2 : 1 / 2 ≤ r
  r_le : r ≤ 2
  depth_nonneg : ∀ μ, j₀ ≤ μ → 0 ≤ F μ
  function_class_monotone : ∀ μ, j₀ ≤ μ → F μ ≤ m
  mu_bound_f : ∀ μ, j₀ ≤ μ → μ * F μ ≤ c * M
  depth_increment_bound : ∀ μ μ', j₀ ≤ μ → μ ≤ μ' → F μ' ≤ F μ + 10
  mono_on_mul : MonotoneOn (fun μ => μ * F μ) (Set.Ici j₀)
  measurable_f : Measurable F
  antitone_t : Antitone t
  t_nonneg_3 : ∀ μ, 0 ≤ t μ
  neighborhood_ordering_transitivity : ∀ μ, t μ ≤ n
  h_top_vanishes : ∀ μ, top ≤ μ → t μ = 0
  f_le_t : ∀ μ ∈ Set.Icc j₀ (r * a), F μ ≤ t μ
  h_j0_pos : 0 < j₀
  j0_le_ra : j₀ ≤ r * a
  exp_bound_2 : 1 ≤ vr
  top_le : top ≤ vr * j₀

theorem depth_monotone_on_positive_reals {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : depth_hypotheses_structure r n F t m c M j₀ vr a top) :
    MonotoneOn (depth F t j₀ vr) (Set.Ioi 0) := by
  intro μ hμ μ' hμ' hle
  simp only [Set.mem_Ioi] at hμ hμ'
  have exp_pos_3 : 0 < vr := lt_of_lt_of_le one_pos h.exp_bound_2
  unfold depth
  by_cases h' : j₀ ≤ μ'
  · have ht' : t (vr * μ') = 0 := h.h_top_vanishes _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h' exp_pos_3.le))
    rw [ht', max_eq_left h', sub_zero, max_eq_left (h.depth_nonneg _ h')]
    by_cases h'' : j₀ ≤ μ
    · have ht'' : t (vr * μ) = 0 :=
        h.h_top_vanishes _ (le_trans h.top_le (mul_le_mul_of_nonneg_left h'' exp_pos_3.le))
      rw [ht'', max_eq_left h'', sub_zero, max_eq_left (h.depth_nonneg _ h'')]
      exact h.mono_on_mul (Set.mem_Ici.2 h'') (Set.mem_Ici.2 h') hle
    · push_neg at h''
      rw [max_eq_right h''.le]
      calc μ * max (F j₀ - t (vr * μ)) 0 ≤ μ * F j₀ := by
            apply mul_le_mul_of_nonneg_left _ hμ.le
            exact max_le (by linarith [h.t_nonneg_3 (vr * μ)]) (h.depth_nonneg _ le_rfl)
        _ ≤ j₀ * F j₀ := mul_le_mul_of_nonneg_right h''.le (h.depth_nonneg _ le_rfl)
        _ ≤ μ' * F μ' := h.mono_on_mul (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h') h'
  · push_neg at h'
    have h'' : μ < j₀ := lt_of_le_of_lt hle h'
    rw [max_eq_right h'.le, max_eq_right h''.le]
    apply mul_le_mul hle _ (le_max_right _ _) hμ'.le
    apply max_le_max _ le_rfl
    have : t (vr * μ') ≤ t (vr * μ) := h.antitone_t (mul_le_mul_of_nonneg_left hle exp_pos_3.le)
    linarith

theorem depth_upper_bound_via_t {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : depth_hypotheses_structure r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : μ ∈ Set.Ioc 0 (r * a)) : depth F t j₀ vr μ ≤ μ * (t μ - t (vr * μ)) := by
  obtain ⟨hμ0, h_valuation_eq_2⟩ := hμ
  have chi_in_weighted_set : F (max μ j₀) ≤ t μ := by
    rcases le_total j₀ μ with hj | hj
    · rw [max_eq_left hj]
      exact h.f_le_t _ ⟨hj, h_valuation_eq_2⟩
    · rw [max_eq_right hj]
      exact le_trans (h.f_le_t _ ⟨le_rfl, h.j0_le_ra⟩) (h.antitone_t hj)
  have htv : t (vr * μ) ≤ t μ := h.antitone_t (le_mul_of_one_le_left hμ0.le h.exp_bound_2)
  unfold depth
  apply mul_le_mul_of_nonneg_left _ hμ0.le
  exact max_le (by linarith) (by linarith)

theorem depth_nonneg_and_bounded {r n m c M j₀ vr a top : ℝ} {F t : ℝ → ℝ} (h : depth_hypotheses_structure r n F t m c M j₀ vr a top)
    {μ : ℝ} (hμ : 0 < μ) : 0 ≤ depth F t j₀ vr μ ∧ depth F t j₀ vr μ ≤ min (m * μ) (c * M) := by
  have hmax : j₀ ≤ max μ j₀ := le_max_right _ _
  have hF0 := h.depth_nonneg _ hmax
  have h_secondary_le : max (F (max μ j₀) - t (vr * μ)) 0 ≤ F (max μ j₀) :=
    max_le (by linarith [h.t_nonneg_3 (vr * μ)]) hF0
  unfold depth
  refine ⟨mul_nonneg hμ.le (le_max_right _ _), le_min ?_ ?_⟩
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left h_secondary_le hμ.le
      _ ≤ μ * m := mul_le_mul_of_nonneg_left (h.function_class_monotone _ hmax) hμ.le
      _ = m * μ := mul_comm _ _
  · calc μ * max (F (max μ j₀) - t (vr * μ)) 0 ≤ μ * F (max μ j₀) :=
          mul_le_mul_of_nonneg_left h_secondary_le hμ.le
      _ ≤ max μ j₀ * F (max μ j₀) := mul_le_mul_of_nonneg_right (le_max_left _ _) hF0
      _ ≤ c * M := h.mu_bound_f _ hmax

theorem depth_ratio_sum_lower_bound (h : ∀ α, depth_hypotheses_structure (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (h_second_component_14 : 0 ≤ infinite_place_coefficient_data) (ratio_le_one : infinite_place_coefficient_data * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * infinite_place_coefficient_data * smooth_cutoff_kernel (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * infinite_place_coefficient_data * smooth_cutoff_kernel (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * infinite_place_coefficient_data + Fintype.card σ * B) {μ : ℝ} (hμ : 0 < μ) :
    (∑ α, r α) * infinite_place_coefficient_data * (smooth_cutoff_kernel (μ / w) - smooth_cutoff_kernel (vr * μ / w)) - Fintype.card σ * (2 * B + 100) ≤
      ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have sieve_bound : 0 < j₀ := (h α₀).h_j0_pos
  have exp_pos_3 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).exp_bound_2
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).r_lower_bound_2
  set S := ∑ α, r α with hS
  set N : ℝ := (Fintype.card σ : ℝ) with hN
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => (hr0 α).le
  have valuation_bound_submodule_2 : 0 ≤ N := Nat.cast_nonneg _
  have hS2 : S ≤ 2 * N := by
    calc S = ∑ α, r α := rfl
      _ ≤ ∑ _α : σ, (2 : ℝ) := Finset.sum_le_sum fun α _ => (h α).r_le
      _ = 2 * N := by simp [hN, mul_comm]
  have h_intro_var_32 : 0 ≤ S * infinite_place_coefficient_data := mul_nonneg hS0 h_second_component_14
  have coeff_eq_x : S * infinite_place_coefficient_data * (12 * (j₀ / w)) ≤ 12 * S := by
    have : infinite_place_coefficient_data * (j₀ / w) ≤ 1 := by rw [← mul_div_assoc]; exact ratio_le_one
    nlinarith
  set μ' := max μ (2 * j₀) with hμ'
  have hper : ∀ α, r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
      r α * (depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ)) := by
    intro α
    have r_mu_bound : 0 < r α * μ := mul_pos (hr0 α) hμ
    have hd : depth (F α) (t α) j₀ vr (r α * μ) / (r α * μ) =
        max (F α (max (r α * μ) j₀) - t α (vr * (r α * μ))) 0 := by
      unfold depth
      exact mul_div_cancel_left₀ _ r_mu_bound.ne'
    rw [hd, show vr * (r α * μ) = r α * (vr * μ) by ring]
    have h1 : F α (r α * μ') ≤ F α (max (r α * μ) j₀) + 10 := by
      apply (h α).depth_increment_bound _ _ (le_max_right _ _)
      apply max_le
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
      · calc j₀ ≤ r α * (2 * j₀) := by nlinarith [(h α).r_lower_bound_2]
          _ ≤ r α * μ' := mul_le_mul_of_nonneg_left (le_max_right _ _) (hr0 α).le
    have h2 := mul_le_mul_of_nonneg_left h1 (hr0 α).le
    calc r α * F α (r α * μ') - 10 * r α - r α * t α (r α * (vr * μ)) ≤
          r α * (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) := by linarith
      _ ≤ r α * max (F α (max (r α * μ) j₀) - t α (r α * (vr * μ))) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (hr0 α).le
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hper α
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have h_f_applied := hF μ' (le_max_right _ _)
  have hT : ∑ α, r α * t α (r α * (vr * μ)) ≤ S * infinite_place_coefficient_data * smooth_cutoff_kernel (vr * μ / w) + N * B + 12 * S := by
    by_cases hc : 2 * j₀ ≤ vr * μ
    · have := ht (vr * μ) hc
      linarith
    · push_neg at hc
      have hsn : ∑ α, r α * t α (r α * (vr * μ)) ≤ ∑ α, r α * n α :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((h α).neighborhood_ordering_transitivity _) (hr0 α).le
      have hG := piecewise_fn_lower_bound_linear (div_pos (mul_pos exp_pos_3 hμ) hw)
      have reduction_coordinate_height_dichotomy : vr * μ / w ≤ 2 * j₀ / w := by gcongr
      have h7 : S * infinite_place_coefficient_data * (6 * (vr * μ / w)) ≤ 12 * S := by
        calc S * infinite_place_coefficient_data * (6 * (vr * μ / w)) ≤ S * infinite_place_coefficient_data * (6 * (2 * j₀ / w)) := by gcongr
          _ = S * infinite_place_coefficient_data * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := coeff_eq_x
      have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left hG h_intro_var_32
      linarith
  have hG' : S * infinite_place_coefficient_data * smooth_cutoff_kernel (μ / w) - 12 * S ≤ S * infinite_place_coefficient_data * smooth_cutoff_kernel (μ' / w) := by
    by_cases norm_inv_two_complex_le_one : 2 * j₀ ≤ μ
    · rw [hμ', max_eq_left norm_inv_two_complex_le_one]
      linarith
    · push_neg at norm_inv_two_complex_le_one
      rw [hμ', max_eq_right norm_inv_two_complex_le_one.le]
      have wronskian_valuation_bounds_2 := piecewise_fn_lower_bound_linear (div_pos (mul_pos two_pos sieve_bound) hw)
      have term_pfijol := f_bounded_by_four (div_pos hμ hw)
      have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left wronskian_valuation_bounds_2 h_intro_var_32
      have h_sub_ne_zero := mul_le_mul_of_nonneg_left term_pfijol h_intro_var_32
      have eval_sum_result : S * infinite_place_coefficient_data * (6 * (2 * j₀ / w)) ≤ 12 * S := by
        calc S * infinite_place_coefficient_data * (6 * (2 * j₀ / w)) = S * infinite_place_coefficient_data * (12 * (j₀ / w)) := by ring
          _ ≤ 12 * S := coeff_eq_x
      linarith
  nlinarith

theorem depth_integral_lower_bound (h : ∀ α, depth_hypotheses_structure (r α) (n α) (F α) (t α) m c M j₀ vr a top) (hw : 0 < w)
    (hm : 0 < m) (ha : a = m ^ 2 * w) (h_second_component_14 : 0 ≤ infinite_place_coefficient_data) (ratio_le_one : infinite_place_coefficient_data * j₀ / w ≤ 1) (hB : 0 ≤ B)
    (hF : ∀ μ, 2 * j₀ ≤ μ → (∑ α, r α) * infinite_place_coefficient_data * smooth_cutoff_kernel (μ / w) - Fintype.card σ * B ≤
      ∑ α, r α * F α (r α * μ))
    (ht : ∀ μ, 2 * j₀ ≤ μ → ∑ α, r α * t α (r α * μ) ≤
      (∑ α, r α) * infinite_place_coefficient_data * smooth_cutoff_kernel (μ / w) + Fintype.card σ * B)
    (hn : ∑ α, r α * n α ≤ 4 * (∑ α, r α) * infinite_place_coefficient_data + Fintype.card σ * B) {P : ℝ} (hP : 0 < P) :
    (∑ α, r α) * infinite_place_coefficient_data * a * (integrated_cutoff_function (m ^ 2 / P) / m ^ 2 -
        integrated_cutoff_function (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P ≤
      ∑ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp
  have exp_pos_3 : 0 < vr := lt_of_lt_of_le one_pos (h α₀).exp_bound_2
  have hr0 : ∀ α, 0 < r α := fun α => lt_of_lt_of_le (by norm_num) (h α).r_lower_bound_2
  have ha0 : 0 < a := by rw [ha]; positivity
  have corollary_Q : 0 < a / P := div_pos ha0 hP
  have hS0 : 0 ≤ ∑ α, r α := Finset.sum_nonneg fun α _ => (hr0 α).le
  have h_intro_var_32 : 0 ≤ (∑ α, r α) * infinite_place_coefficient_data := mul_nonneg hS0 h_second_component_14
  have hsub : ∀ α, ∫ μ in Set.Ioc 0 (r α * a / P), depth (F α) (t α) j₀ vr μ / μ =
      ∫ ν in Set.Ioc 0 (a / P), r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    intro α
    rw [← intervalIntegral.integral_of_le (div_pos (mul_pos (hr0 α) ha0) hP).le,
      ← intervalIntegral.integral_of_le corollary_Q.le]
    have key := intervalIntegral.integral_comp_mul_left (a := 0) (b := a / P)
      (f := fun μ => depth (F α) (t α) j₀ vr μ / μ) (hr0 α).ne'
    simp only [mul_zero, smul_eq_mul] at key
    rw [intervalIntegral.integral_const_mul, key, ← mul_assoc, mul_inv_cancel₀ (hr0 α).ne', one_mul,
      mul_div_assoc]
  have hgm : ∀ α, Measurable fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := fun α =>
    measurable_const.mul (((depth_measurable_additive_combinatorics_sieve (h α).measurable_f (h α).antitone_t j₀ vr).comp
      (measurable_const.mul measurable_id)).div (measurable_const.mul measurable_id))
  have hgi : ∀ α, IntegrableOn (fun ν => r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)))
      (Set.Ioc 0 (a / P)) := by
    intro α
    refine bounded_measurable_implies_integrable_on_ioc (C := r α * m) (hgm α) fun ν hν => ?_
    have h_hypothesis_4 : 0 < r α * ν := mul_pos (hr0 α) hν.1
    obtain ⟨h0, h1⟩ := depth_nonneg_and_bounded (h α) h_hypothesis_4
    have zero_character_bounded_denominator : 0 ≤ depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) := div_nonneg h0 h_hypothesis_4.le
    have integral_valued_implies_bounded_denominator : depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν) ≤ m := by
      rw [div_le_iff₀ h_hypothesis_4]
      exact le_trans h1 (min_le_left _ _)
    rw [abs_of_nonneg (mul_nonneg (hr0 α).le zero_character_bounded_denominator)]
    exact mul_le_mul_of_nonneg_left integral_valued_implies_bounded_denominator (hr0 α).le
  have h_implication : ∀ (k : ℝ), 0 < k → ∀ ν ∈ Set.Ioc 0 (a / P), |smooth_cutoff_kernel (k * ν / w)| ≤ 4 := by
    intro k hk ν hν
    have hpos : 0 < k * ν / w := div_pos (mul_pos hk hν.1) hw
    rw [abs_of_nonneg (piecewise_fn_nonneg hpos)]
    exact f_bounded_by_four hpos
  have coeff_zero_ne : ∀ (k : ℝ), 0 < k → IntervalIntegrable (fun ν => smooth_cutoff_kernel (k * ν / w)) volume 0 (a / P) :=
    fun k hk => (intervalIntegrable_iff_integrableOn_Ioc_of_le corollary_Q.le).2
      (bounded_measurable_implies_integrable_on_ioc (smooth_cutoff_kernel_measurable_additive_combinatorics_sieve_2.comp
        ((measurable_const.mul measurable_id).div_const w)) (h_implication k hk))
  set L : ℝ → ℝ := fun ν => (∑ α, r α) * infinite_place_coefficient_data * (smooth_cutoff_kernel (1 * ν / w) - smooth_cutoff_kernel (vr * ν / w)) -
    Fintype.card σ * (2 * B + 100) with hL
  have h_one_le_pow_13 : IntervalIntegrable L volume 0 (a / P) :=
    (((coeff_zero_ne 1 one_pos).sub (coeff_zero_ne vr exp_pos_3)).const_mul _).sub intervalIntegrable_const
  have h_final : ∫ ν in (0 : ℝ)..(a / P), L ν = (∑ α, r α) * infinite_place_coefficient_data * (w * integrated_cutoff_function (a / P / w) -
      (w / vr) * integrated_cutoff_function (a / P / (w / vr))) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    have e1 : ∀ ν : ℝ, 1 * ν / w = ν / w := fun ν => by ring
    have e2 : ∀ ν : ℝ, vr * ν / w = ν / (w / vr) := fun ν => by field_simp
    rw [hL, intervalIntegral.integral_sub (((coeff_zero_ne 1 one_pos).sub (coeff_zero_ne vr exp_pos_3)).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (coeff_zero_ne 1 one_pos) (coeff_zero_ne vr exp_pos_3), intervalIntegral.integral_const]
    simp only [e1, e2, integral_substitution hw, integral_substitution (div_pos hw exp_pos_3),
      sub_zero, smul_eq_mul]
    ring
  have hmono : ∫ ν in Set.Ioc 0 (a / P), L ν ≤
      ∫ ν in Set.Ioc 0 (a / P), ∑ α, r α * (depth (F α) (t α) j₀ vr (r α * ν) / (r α * ν)) := by
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le corollary_Q.le).1 h_one_le_pow_13)
      (integrable_finset_sum _ fun α _ => hgi α) measurableSet_Ioc fun ν hν => ?_
    have := depth_ratio_sum_lower_bound h hw h_second_component_14 ratio_le_one hB hF ht hn hν.1
    simpa [hL] using this
  rw [← intervalIntegral.integral_of_le corollary_Q.le, h_final, integral_finset_sum _ fun α _ => hgi α] at hmono
  rw [Finset.sum_congr rfl fun α _ => hsub α]
  have eval_rename_sum_inr_eq_aeval_map : a / P / w = m ^ 2 / P := by rw [ha]; field_simp
  have bounded_rational_projection_from_linear_map : a / P / (w / vr) = vr * m ^ 2 / P := by rw [ha]; field_simp
  rw [eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map] at hmono
  have bounded_height_and_index_main_implication : (∑ α, r α) * infinite_place_coefficient_data * a * (integrated_cutoff_function (m ^ 2 / P) / m ^ 2 -
        integrated_cutoff_function (vr * m ^ 2 / P) / (vr * m ^ 2)) - Fintype.card σ * (2 * B + 100) * a / P =
      (∑ α, r α) * infinite_place_coefficient_data * (w * integrated_cutoff_function (m ^ 2 / P) -
        (w / vr) * integrated_cutoff_function (vr * m ^ 2 / P)) - Fintype.card σ * (2 * B + 100) * (a / P) := by
    rw [ha]; field_simp
  rw [bounded_height_and_index_main_implication]
  exact hmono

end additive_combinatorics_sieve

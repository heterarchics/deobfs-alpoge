module
public import Proofs.disjoint_support_weighted_sum
public import Proofs.depth_cutoff_integral
public import Proofs.integral_min_inequality
public import Proofs.measurable_step_function_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

namespace additive_combinatorics_sieve
open entropy_decomposition_determinant MeasureTheory

private theorem sieve_levels_disjoint {g : Parameters} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.scaled_indicator i) (hj : μ ∈ g.scaled_indicator j) :
    i = j := by
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, g.β * Real.exp (a * g.η) < μ → μ ≤ g.β * Real.exp ((b + 1) * g.η) → a < b + 1 := by
    intro a b h1 h2
    have h3 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) :=
      lt_of_mul_lt_mul_left (h1.trans_le h2) g.beta_pos_x.le
    rw [Real.exp_lt_exp] at h3
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.h_eta_pos_3.le
    exact_mod_cast h4
  have := key i j hi.1 hj.2
  have := key j i hj.1 hi.2
  omega

private theorem interval_lower_bound {g : Parameters} {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.scaled_indicator i) : g.β < μ := by
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hμ
  calc g.β ≤ g.β * Real.exp (i * g.η) :=
        le_mul_of_one_le_right g.beta_pos_x.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_3.le))
    _ < μ := hμ.1

private theorem interval_subset_range {g : Parameters} {i : ℕ} (hi : i < g.K) :
    g.scaled_indicator i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  intro μ hμ
  refine ⟨interval_lower_bound hμ, ?_⟩
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hμ
  have h_dim_extension : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
  exact hμ.2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_dim_extension g.h_eta_pos_3.le)) g.beta_pos_x.le)

private theorem interval_existence (g : Parameters) {a b : ℕ} {μ : ℝ} (h1 : g.β * Real.exp (a * g.η) < μ)
    (h2 : μ ≤ g.β * Real.exp (b * g.η)) : ∃ i, a ≤ i ∧ i < b ∧ μ ∈ g.scaled_indicator i := by
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_3
  have hμ : 0 < μ := lt_of_le_of_lt (by positivity) h1
  set x := Real.log (μ / g.β) / g.η with hx
  have h_mu_exists_2 : μ = g.β * Real.exp (x * g.η) := by
    rw [hx, div_mul_cancel₀ _ hη.ne', Real.exp_log (div_pos hμ hβ)]
    field_simp
  have hax : (a : ℝ) < x := by
    rw [h_mu_exists_2] at h1
    have := lt_of_mul_lt_mul_left h1 hβ.le
    rw [Real.exp_lt_exp] at this
    exact lt_of_mul_lt_mul_right this hη.le
  have hxb : x ≤ b := by
    rw [h_mu_exists_2] at h2
    have := le_of_mul_le_mul_left h2 hβ
    rw [Real.exp_le_exp] at this
    exact le_of_mul_le_mul_right this hη
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hax.le
  have hc1 : a < ⌈x⌉₊ := Nat.lt_ceil.mpr hax
  have hcb : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hxb
  have hcx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  have hxc : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  refine ⟨⌈x⌉₊ - 1, by omega, by omega, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = ⌈x⌉₊ - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  simp only [Parameters.scaled_indicator, Set.mem_Ioc, hcast]
  rw [h_mu_exists_2]
  constructor
  · apply mul_lt_mul_of_pos_left _ hβ
    rw [Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_right (by linarith) hη
  · apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) hη.le

private theorem interval_shift_by_exp {g : Parameters} {i : ℕ} (L : ℕ) {μ : ℝ} (hμ : μ ∈ g.scaled_indicator i) :
    Real.exp (L * g.η) * μ ∈ g.scaled_indicator (i + L) := by
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hμ ⊢
  have he : 0 < Real.exp (L * g.η) := Real.exp_pos _
  push_cast
  constructor
  · calc g.β * Real.exp ((i + L) * g.η) = Real.exp (L * g.η) * (g.β * Real.exp (i * g.η)) := by
          rw [add_mul, Real.exp_add]; ring
      _ < Real.exp (L * g.η) * μ := mul_lt_mul_of_pos_left hμ.1 he
  · calc Real.exp (L * g.η) * μ ≤ Real.exp (L * g.η) * (g.β * Real.exp ((i + 1) * g.η)) :=
          mul_le_mul_of_nonneg_left hμ.2 he.le
      _ = g.β * Real.exp ((i + L + 1) * g.η) := by
          rw [show ((i : ℝ) + L + 1) * g.η = L * g.η + (i + 1) * g.η by ring, Real.exp_add]; ring

private theorem indicator_sum_picks_coefficient (g : Parameters) (c : ℕ → ℝ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.scaled_indicator i) :
    ∑ j ∈ Finset.range g.K, c j * (g.scaled_indicator j).indicator 1 μ = c i := by
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hμ]
  · intro j _ hj
    have : μ ∉ g.scaled_indicator j := fun h => hj (sieve_levels_disjoint h hμ)
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

private theorem indicator_sum_vanishes_additive_combinatorics_sieve (g : Parameters) (c : ℕ → ℝ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.scaled_indicator i) :
    ∑ j ∈ Finset.range g.K, c j * (g.scaled_indicator j).indicator 1 μ = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp [Set.indicator_of_notMem (hμ j (Finset.mem_range.mp hj))]

private theorem CoefficientData.section_evaluation_on_interval {g : Parameters} (S : CoefficientData g) {i : ℕ} (hi : i < g.K) {μ : ℝ}
    (hμ : μ ∈ g.scaled_indicator i) : S.weighted_sum_f μ = S.f i := by
  unfold CoefficientData.weighted_sum_f
  exact indicator_sum_picks_coefficient g (fun j => (S.f j : ℝ)) hi hμ

private theorem CoefficientData.lower_cdf_vanishes_outside_support {g : Parameters} (S : CoefficientData g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.scaled_indicator i) :
    S.weighted_sum_f μ = 0 := by
  unfold CoefficientData.weighted_sum_f
  exact indicator_sum_vanishes_additive_combinatorics_sieve g (fun j => (S.f j : ℝ)) hμ

private theorem CoefficientData.upper_cdf_vanishes_outside_support {g : Parameters} (S : CoefficientData g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.scaled_indicator i) :
    S.weighted_sum_phi μ = 0 := by
  unfold CoefficientData.weighted_sum_phi
  exact indicator_sum_vanishes_additive_combinatorics_sieve g (fun j => (S.φ j : ℝ)) hμ

private theorem CoefficientData.lower_cdf_nonneg {g : Parameters} (S : CoefficientData g) (μ : ℝ) : 0 ≤ S.weighted_sum_f μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

private theorem CoefficientData.upper_cdf_bounded_zero_one {g : Parameters} (S : CoefficientData g) (μ : ℝ) : 0 ≤ S.weighted_sum_phi μ ∧ S.weighted_sum_phi μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.scaled_indicator i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.step_function_on_interval_additive_combinatorics_sieve_2 hi hμ]
    exact ⟨NNReal.coe_nonneg _, by exact_mod_cast S.phi_le_one i⟩
  · push Not at h
    rw [S.upper_cdf_vanishes_outside_support h]
    exact ⟨le_rfl, zero_le_one⟩

private theorem CoefficientData.lower_cdf_measurable {g : Parameters} (S : CoefficientData g) : Measurable S.weighted_sum_f := by
  unfold CoefficientData.weighted_sum_f
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem CoefficientData.upper_cdf_measurable {g : Parameters} (S : CoefficientData g) : Measurable S.weighted_sum_phi := by
  unfold CoefficientData.weighted_sum_phi
  exact Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_one.indicator measurableSet_Ioc)

private theorem CoefficientData.upper_cdf_one_implies_min_identity {g : Parameters} (S : CoefficientData g) (hφ : ∀ i, S.φ i = 1) {s : ℝ} (hs : 0 ≤ s)
    (μ : ℝ) : S.weighted_sum_phi μ * min (S.weighted_sum_f μ * μ) s = min (S.weighted_sum_f μ * μ) s := by
  by_cases h : ∃ i < g.K, μ ∈ g.scaled_indicator i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [S.step_function_on_interval_additive_combinatorics_sieve_2 hi hμ, hφ i]
    simp
  · push Not at h
    rw [S.upper_cdf_vanishes_outside_support h, S.lower_cdf_vanishes_outside_support h]
    simp [min_eq_left hs]

private theorem CoefficientData.integrable_on_upper_lower_cdf_ratio {g : Parameters} (S : CoefficientData g) {s : ℝ} (hs : 0 ≤ s) (c : ℝ) :
    IntegrableOn (fun μ => S.weighted_sum_phi μ * min (S.weighted_sum_f μ * μ) s / μ) (Set.Ioi c) := by
  have hmeas : Measurable (fun μ => S.weighted_sum_phi μ * min (S.weighted_sum_f μ * μ) s / μ) :=
    (S.upper_cdf_measurable.mul ((S.lower_cdf_measurable.mul measurable_id).min measurable_const)).div measurable_id
  have hind : (fun μ => S.weighted_sum_phi μ * min (S.weighted_sum_f μ * μ) s / μ) =
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator
        (fun μ => S.weighted_sum_phi μ * min (S.weighted_sum_f μ * μ) s / μ) := by
    funext μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      have : ∀ i < g.K, μ ∉ g.scaled_indicator i := fun i hi h => hμ (interval_subset_range hi h)
      rw [S.upper_cdf_vanishes_outside_support this, zero_mul, zero_div]
  have hon : IntegrableOn (fun μ => S.weighted_sum_phi μ * min (S.weighted_sum_f μ * μ) s / μ)
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
    refine Measure.integrableOn_of_bounded (M := s / g.β) measure_Ioc_lt_top.ne
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
    have hμ0 : 0 < μ := g.beta_pos_x.trans hμ.1
    obtain ⟨h0, h1⟩ := S.upper_cdf_bounded_zero_one μ
    have hm0 : 0 ≤ min (S.weighted_sum_f μ * μ) s := le_min (mul_nonneg (S.lower_cdf_nonneg μ) hμ0.le) hs
    have hm1 : min (S.weighted_sum_f μ * μ) s ≤ s := min_le_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg h0 hm0) hμ0.le)]
    calc S.weighted_sum_phi μ * min (S.weighted_sum_f μ * μ) s / μ ≤ s / μ := by
          apply div_le_div_of_nonneg_right _ hμ0.le
          nlinarith
      _ ≤ s / g.β := div_le_div_of_nonneg_left hs g.beta_pos_x hμ.1.le
  rw [hind]
  exact (hon.integrable_indicator measurableSet_Ioc).integrableOn

private theorem CoefficientData.upper_lower_cdf_ratio_nonneg {g : Parameters} (S : CoefficientData g) {s μ : ℝ} (hs : 0 ≤ s) (hμ : 0 < μ) :
    0 ≤ S.weighted_sum_phi μ * min (S.weighted_sum_f μ * μ) s / μ :=
  div_nonneg (mul_nonneg (S.upper_cdf_bounded_zero_one μ).1 (le_min (mul_nonneg (S.lower_cdf_nonneg μ) hμ.le) hs)) hμ.le

private theorem flat_sequence.filtration_index_agrees {g : Parameters} {L : ℕ} (t : flat_sequence g L) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.scaled_indicator j) :
    t.flat_sequence_weight μ = t.amf_construction j := by
  unfold flat_sequence.flat_sequence_weight
  split_ifs with hle
  · exact absurd hle (not_le.mpr (interval_lower_bound hμ))
  by_cases hj : j < g.K
  · exact indicator_sum_picks_coefficient g (fun i => (t.amf_construction i : ℝ)) hj hμ
  · rw [indicator_sum_vanishes_additive_combinatorics_sieve g _ (fun i hi h => hj (by rwa [sieve_levels_disjoint h hμ] at hi)),
      t.zero j (not_lt.mp hj)]
    simp

theorem depth_integral_upper_bound {g : Parameters} {L : ℕ} (amf_construction : flat_sequence g L) {iA commuting_subalgebra_def : ℕ} (hK : g.K ≤ 2 * L) (hL : L ≤ iA)
    (h_compat : iA ≤ commuting_subalgebra_def) (htA : commuting_subalgebra_def ≤ g.K) (h1 : ∀ i, iA ≤ i → i < commuting_subalgebra_def → amf_construction.amf_construction i = 1) (h0 : ∀ i, commuting_subalgebra_def ≤ i → amf_construction.amf_construction i = 0)
    {r m c M j₀ vr a top : ℝ} {F : ℝ → ℝ} (hD : depth_hypotheses_structure r amf_construction.n F amf_construction.flat_sequence_weight m c M j₀ vr a top)
    (coord_i_le_k_sq : vr = Real.exp (L * g.η)) (sieve_bound_2 : j₀ = g.β * vr) (hH : r * a = g.β * Real.exp (commuting_subalgebra_def * g.η))
    {P : ℕ} (hP : 2 ≤ P) (h_sum_bound_24 : 4 * (r * a) / P ≤ g.β * Real.exp (iA * g.η)) {s ϑ : ℝ} (h_threshold_pos : 0 ≤ ϑ)
    (hs : s = depth F amf_construction.flat_sequence_weight j₀ vr (r * a / P) ∨ (s = 0 ∧ depth F amf_construction.flat_sequence_weight j₀ vr (r * a / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (r * a / P), depth F amf_construction.flat_sequence_weight j₀ vr μ / μ) -
        4 * amf_construction.n * (g.β * Real.exp (iA * g.η)) / P - ϑ * Real.log (r * a / g.β) -
        4 * g.η * s * (g.K * g.η) ≤
      (g.interval_indicator_function iA commuting_subalgebra_def).power_param (r * a) s P + (amf_construction.truncated_function_extension iA).power_param (g.β * Real.exp (iA * g.η)) s P -
        s * Real.log P := by
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_3
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have h_h_pos : 0 < r * a := by rw [hH]; positivity
  have hs0 : 0 ≤ s := by
    rcases hs with hs | ⟨hs, _⟩
    · rw [hs]; exact (depth_nonneg_and_bounded hD (div_pos h_h_pos hP0)).1
    · rw [hs]
  have exp_nilpotent_intertiner : ∀ x y : ℕ, x ≤ y → g.β * Real.exp (x * g.η) ≤ g.β * Real.exp (y * g.η) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy) hη.le))
      hβ.le
  have h_diff_det_2 : ∀ i < g.K, ∀ μ ∈ g.scaled_indicator i,
      (amf_construction.truncated_function_extension iA).weighted_sum_f μ = if i < iA then (amf_construction.min_remainder i : ℝ) else 0 := by
    intro i hi μ hμ
    rw [CoefficientData.section_evaluation_on_interval _ hi hμ]
    by_cases h' : i < iA <;> simp [flat_sequence.truncated_function_extension, h']
  have h_exists_28 : ∀ i < g.K, ∀ μ ∈ g.scaled_indicator i,
      (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ = if iA ≤ i ∧ i < commuting_subalgebra_def then (1 : ℝ) else 0 := by
    intro i hi μ hμ
    rw [CoefficientData.section_evaluation_on_interval _ hi hμ]
    by_cases h' : iA ≤ i ∧ i < commuting_subalgebra_def <;> simp [Parameters.interval_indicator_function, h']
  have hn1 : iA < commuting_subalgebra_def → (1 : ℝ) ≤ amf_construction.n := by
    intro hlt
    have e2 : amf_construction.amf_construction iA ≤ amf_construction.amf_construction 0 := amf_construction.anti (Nat.zero_le iA)
    rw [h1 iA le_rfl hlt] at e2
    show (1 : ℝ) ≤ (amf_construction.amf_construction 0 : ℝ)
    exact_mod_cast e2
  have valuation_subring_integral : ∀ μ, μ ≤ g.β * Real.exp (iA * g.η) → (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ = 0 := by
    intro μ hμ
    by_cases h' : ∃ i < g.K, μ ∈ g.scaled_indicator i
    · obtain ⟨i, hi, h_is_integral_9⟩ := h'
      rw [h_exists_28 i hi μ h_is_integral_9, if_neg]
      rintro ⟨hi1, -⟩
      have hlo : g.β * Real.exp (i * g.η) < μ := by
        simp only [Parameters.scaled_indicator, Set.mem_Ioc] at h_is_integral_9
        exact h_is_integral_9.1
      linarith [exp_nilpotent_intertiner iA i hi1]
    · push Not at h'
      exact CoefficientData.lower_cdf_vanishes_outside_support _ h'
  have analytic_approx_3 : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ = 1 ∧
      (amf_construction.truncated_function_extension iA).weighted_sum_f μ = 0 := by
    rintro μ ⟨hlo, hhi⟩
    obtain ⟨i, hi1, norm_inv_two_i_complex_le_one, h_is_integral_9⟩ := interval_existence g hlo (hhi.trans_eq hH)
    have h_dim_extension : i < g.K := by omega
    rw [h_exists_28 i h_dim_extension μ h_is_integral_9, h_diff_det_2 i h_dim_extension μ h_is_integral_9]
    simp [not_lt.mpr hi1, hi1, norm_inv_two_i_complex_le_one]
  have rational_in_zmultiples_implies_zero : ∀ μ, 0 ≤ (amf_construction.truncated_function_extension iA).weighted_sum_f μ + (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ := fun μ =>
    add_nonneg (CoefficientData.lower_cdf_nonneg _ μ) (CoefficientData.lower_cdf_nonneg _ μ)
  have bilinear_form_neg_left : ∀ μ, (amf_construction.truncated_function_extension iA).weighted_sum_f μ + (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ ≤ amf_construction.n := by
    intro μ
    by_cases h' : ∃ i < g.K, μ ∈ g.scaled_indicator i
    · obtain ⟨i, hi, h_is_integral_9⟩ := h'
      rw [h_diff_det_2 i hi μ h_is_integral_9, h_exists_28 i hi μ h_is_integral_9]
      have h_bundle_exists : (amf_construction.min_remainder i : ℝ) ≤ amf_construction.n := by
        show (amf_construction.min_remainder i : ℝ) ≤ (amf_construction.amf_construction 0 : ℝ)
        exact_mod_cast (Nat.sub_le _ _).trans (amf_construction.anti (Nat.zero_le i))
      by_cases hi' : i < iA
      · rw [if_pos hi', if_neg (by omega), add_zero]
        exact h_bundle_exists
      · rw [if_neg hi', zero_add]
        split_ifs with h''
        · exact hn1 (by omega)
        · exact Nat.cast_nonneg _
    · push Not at h'
      rw [CoefficientData.lower_cdf_vanishes_outside_support _ h', CoefficientData.lower_cdf_vanishes_outside_support _ h', add_zero]
      exact Nat.cast_nonneg _
  have hfm : Measurable fun μ => (amf_construction.truncated_function_extension iA).weighted_sum_f μ + (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ :=
    (CoefficientData.lower_cdf_measurable _).add (CoefficientData.lower_cdf_measurable _)
  have w_choice : ∀ μ < g.β, (amf_construction.truncated_function_extension iA).weighted_sum_f μ + (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ = 0 := by
    intro μ hμ
    have h' : ∀ i < g.K, μ ∉ g.scaled_indicator i := fun i _ h => absurd (interval_lower_bound h) (not_lt.mpr hμ.le)
    rw [CoefficientData.lower_cdf_vanishes_outside_support _ h', CoefficientData.lower_cdf_vanishes_outside_support _ h', add_zero]
  have hf1 : ∀ μ ∈ Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a),
      (amf_construction.truncated_function_extension iA).weighted_sum_f μ + (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ = 1 := by
    intro μ hμ
    rw [(analytic_approx_3 μ hμ).1, (analytic_approx_3 μ hμ).2, zero_add]
  have h_rat_between_2 : ∀ μ ∈ Set.Ioc 0 (r * a), 0 ≤ depth F amf_construction.flat_sequence_weight j₀ vr μ ∧
      depth F amf_construction.flat_sequence_weight j₀ vr μ ≤ μ * ((amf_construction.truncated_function_extension iA).weighted_sum_f μ + (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ) := by
    rintro μ ⟨hμ0, h_mul_ne_zero⟩
    refine ⟨(depth_nonneg_and_bounded hD hμ0).1, (depth_upper_bound_via_t hD ⟨hμ0, h_mul_ne_zero⟩).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hμ0.le
    by_cases hμβ : μ ≤ g.β
    · have hTμ : amf_construction.flat_sequence_weight μ = amf_construction.n := by
        unfold flat_sequence.flat_sequence_weight
        rw [if_pos hμβ]
        rfl
      have h_moller_condition : amf_construction.flat_sequence_weight (vr * μ) = amf_construction.n := by
        by_cases boolean_component_weight : vr * μ ≤ g.β
        · unfold flat_sequence.flat_sequence_weight; rw [if_pos boolean_component_weight]; rfl
        · have hv' : vr * μ ≤ g.β * Real.exp (L * g.η) := by
            rw [coord_i_le_k_sq]
            nlinarith [Real.exp_pos (L * g.η)]
          obtain ⟨j, -, h_s_lt_j_plus_l, hj⟩ := interval_existence g (a := 0) (b := L) (by simpa using not_le.mp boolean_component_weight) hv'
          rw [flat_sequence.filtration_index_agrees amf_construction hj, amf_construction.flat j h_s_lt_j_plus_l]
          rfl
      rw [hTμ, h_moller_condition, sub_self]
      exact rational_in_zmultiples_implies_zero μ
    · obtain ⟨i, -, hi, h_is_integral_9⟩ := interval_existence g (a := 0) (b := commuting_subalgebra_def) (by simpa using not_le.mp hμβ)
        (h_mul_ne_zero.trans_eq hH)
      have h_dim_extension : i < g.K := by omega
      rw [flat_sequence.filtration_index_agrees amf_construction h_is_integral_9, coord_i_le_k_sq, flat_sequence.filtration_index_agrees amf_construction (interval_shift_by_exp L h_is_integral_9), h_diff_det_2 i h_dim_extension μ h_is_integral_9,
        h_exists_28 i h_dim_extension μ h_is_integral_9]
      by_cases h_subset_4 : i < iA
      · rw [if_pos h_subset_4, if_neg (by omega), add_zero]; unfold flat_sequence.min_remainder
        rw [Nat.cast_sub (amf_construction.anti (Nat.le_add_right i L))]
      · rw [if_neg h_subset_4, if_pos ⟨not_lt.mp h_subset_4, hi⟩, h1 i (not_lt.mp h_subset_4) hi, h0 (i + L) (by omega)]
        norm_num
  have h_beta_bounded : g.β ≤ r * a := by
    rw [hH]; exact le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have conductor_discriminant_bound_height_and_lattice_definitions : g.β * Real.exp (iA * g.η) ≤ r * a := by rw [hH]; exact exp_nilpotent_intertiner iA commuting_subalgebra_def h_compat
  have poly_q := integral_inequality_with_min (f := fun μ => (amf_construction.truncated_function_extension iA).weighted_sum_f μ + (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ)
    (de := depth F amf_construction.flat_sequence_weight j₀ vr) (n := (amf_construction.n : ℝ)) (β := g.β) (h := g.β * Real.exp (iA * g.η))
    (H := r * a) (P := (P : ℝ)) (s := s) (ϑ := ϑ) rational_in_zmultiples_implies_zero bilinear_form_neg_left hfm w_choice hf1 (depth_monotone_on_positive_reals hD) h_rat_between_2 hβ h_beta_bounded
    (by positivity) conductor_discriminant_bound_height_and_lattice_definitions hP2 h_sum_bound_24 h_threshold_pos hs
  beta_reduce at poly_q
  have hI1 : (∫ μ in Set.Ioc (4 * (g.β * Real.exp (iA * g.η)) / P) (g.β * Real.exp (iA * g.η)),
        min (μ * ((amf_construction.truncated_function_extension iA).weighted_sum_f μ + (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ)) s / μ) ≤
      ∫ μ in Set.Ioi (4 * (g.β * Real.exp (iA * g.η)) / P),
        (amf_construction.truncated_function_extension iA).weighted_sum_phi μ * min ((amf_construction.truncated_function_extension iA).weighted_sum_f μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (amf_construction.truncated_function_extension iA).weighted_sum_phi μ * min ((amf_construction.truncated_function_extension iA).weighted_sum_f μ * μ) s / μ)]
    · apply setIntegral_mono_set (CoefficientData.integrable_on_upper_lower_cdf_ratio _ hs0 _) _ Set.Ioc_subset_Ioi_self.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact CoefficientData.upper_lower_cdf_ratio_nonneg _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [valuation_subring_integral μ hμ.2, add_zero, CoefficientData.upper_cdf_one_implies_min_identity _ (fun _ => rfl) hs0, mul_comm]
  have hI2 : (∫ μ in Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a), min μ s / μ) ≤
      ∫ μ in Set.Ioi (4 * (r * a) / P), (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_phi μ * min ((g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ * μ) s / μ := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun μ => (g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_phi μ * min ((g.interval_indicator_function iA commuting_subalgebra_def).weighted_sum_f μ * μ) s / μ)]
    · have hsub : Set.Ioc (g.β * Real.exp (iA * g.η)) (r * a) ⊆ Set.Ioi (4 * (r * a) / P) :=
        fun μ hμ => lt_of_le_of_lt h_sum_bound_24 hμ.1
      apply setIntegral_mono_set (CoefficientData.integrable_on_upper_lower_cdf_ratio _ hs0 _) _ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
      exact CoefficientData.upper_lower_cdf_ratio_nonneg _ hs0 (lt_of_le_of_lt (by positivity) hμ)
    · intro μ hμ
      simp only
      rw [CoefficientData.upper_cdf_one_implies_min_identity _ (fun _ => rfl) hs0, (analytic_approx_3 μ hμ).1, one_mul]
  have h_main_conjunction := (amf_construction.truncated_function_extension iA).tail_integral_minus_correction_bound (hi := g.β * Real.exp (iA * g.η)) (P := P) hs0 (by omega)
    (by positivity)
  have G2 := (g.interval_indicator_function iA commuting_subalgebra_def).tail_integral_minus_correction_bound (hi := r * a) (P := P) hs0 (by omega) h_h_pos.le
  linarith

end additive_combinatorics_sieve

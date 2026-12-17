module
public import Proofs.additive_sieve_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant MeasureTheory

theorem Parameters.measurable_set_g_interval (g : Parameters) (i : ℕ) : MeasurableSet (g.scaled_indicator i) := measurableSet_Ioc

theorem Parameters.exp_step_factorization (g : Parameters) (i : ℕ) :
    g.β * Real.exp ((i + 1) * g.η) = g.β * Real.exp (i * g.η) * Real.exp g.η := by
  rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem Parameters.sequence_sets_disjoint (g : Parameters) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.scaled_indicator i) (g.scaled_indicator j) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)).symm
  rw [Set.disjoint_left]
  intro μ h_is_integral_9 log_height_bound_4
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at h_is_integral_9 log_height_bound_4
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this g.h_eta_pos_3.le
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.beta_pos_x.le
  linarith [h_is_integral_9.2, log_height_bound_4.1]

theorem CoefficientData.step_function_on_interval_additive_combinatorics_sieve_2 {g : Parameters} (S : CoefficientData g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.scaled_indicator i₀) :
    S.weighted_sum_phi μ = S.φ i₀ := by
  unfold CoefficientData.weighted_sum_phi
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ kernel_nonzero
    have : μ ∉ g.scaled_indicator i := fun h => Set.disjoint_left.mp (g.sequence_sets_disjoint kernel_nonzero) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem CoefficientData.step_function_on_interval_additive_combinatorics_sieve_3 {g : Parameters} (S : CoefficientData g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.scaled_indicator i₀) :
    S.weighted_sum_f μ = S.f i₀ := by
  unfold CoefficientData.weighted_sum_f
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ kernel_nonzero
    have : μ ∉ g.scaled_indicator i := fun h => Set.disjoint_left.mp (g.sequence_sets_disjoint kernel_nonzero) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem CoefficientData.step_function_zero_outside_intervals {g : Parameters} (S : CoefficientData g) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.scaled_indicator i) :
    S.weighted_sum_phi μ = 0 := by
  unfold CoefficientData.weighted_sum_phi
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem CoefficientData.product_decomposition_with_phase {g : Parameters} (S : CoefficientData g) (s μ : ℝ) :
    S.weighted_sum_phi μ * min (S.weighted_sum_f μ * μ) s / μ =
      ∑ i ∈ Finset.range g.K, (g.scaled_indicator i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.scaled_indicator i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [S.step_function_on_interval_additive_combinatorics_sieve_2 hi₀ hμ, S.step_function_on_interval_additive_combinatorics_sieve_3 hi₀ hμ, Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hμ]
    · intro i _ kernel_nonzero
      have : μ ∉ g.scaled_indicator i := fun h' => Set.disjoint_left.mp (g.sequence_sets_disjoint kernel_nonzero) h' hμ
      simp [Set.indicator_apply, this]
    · intro h'; exact absurd (Finset.mem_range.mpr hi₀) h'
  · push_neg at h
    rw [S.step_function_zero_outside_intervals h, zero_mul, zero_div]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem Parameters.exp_eta_bounds (g : Parameters) : Real.exp g.η - 1 ≤ 2 * g.η ∧ Real.exp g.η ≤ 4 / 3 := by
  have h := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos g.h_eta_pos_3]; linarith [g.eta_bound_5])
  rw [abs_of_pos g.h_eta_pos_3] at h
  have h1 := (le_abs_self _).trans h
  exact ⟨h1, by linarith [g.eta_bound_5]⟩

theorem CoefficientData.integrable_on_interval {g : Parameters} (S : CoefficientData g) (s : ℝ) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) (g.scaled_indicator i) := by
  have hlo : 0 < g.β * Real.exp (i * g.η) := mul_pos g.beta_pos_x (Real.exp_pos _)
  have hc : ContinuousOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · exact (continuous_const.mul ((continuous_const.mul continuous_id).min continuous_const)).continuousOn
    · intro x hx; exact (lt_of_lt_of_le hlo hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem CoefficientData.integral_bound_on_measure_set {g : Parameters} (S : CoefficientData g) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    ∫ μ in g.scaled_indicator i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤
      g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s + 2 * g.η ^ 2 * s := by
  have hη := g.h_eta_pos_3
  obtain ⟨h_poly_ineq_3, -⟩ := g.exp_eta_bounds
  have hint := S.integrable_on_interval s i
  have bound_monotone_exponent := g.exp_step_factorization i
  set lo := g.β * Real.exp (i * g.η) with h_lo_def_2
  have hlo : 0 < lo := mul_pos g.beta_pos_x (Real.exp_pos _)
  have bound_second : g.scaled_indicator i = Set.Ioc lo (lo * Real.exp g.η) := by rw [← bound_monotone_exponent]; rfl
  rw [bound_second] at hint ⊢
  set m := min ((S.f i : ℝ) * lo) s with m_def_15
  have phi_bound : (0 : ℝ) ≤ S.φ i := NNReal.coe_nonneg _
  have hφ1 : (S.φ i : ℝ) ≤ 1 := by exact_mod_cast S.phi_le_one i
  have rational_in_zmultiples_implies_zero : (0 : ℝ) ≤ S.f i := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := le_min (mul_nonneg rational_in_zmultiples_implies_zero hlo.le) hs
  have hms : m ≤ s := min_le_right _ _
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have existence_special_eigenvector : ∀ μ ∈ Set.Ioc lo (lo * Real.exp g.η),
      (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤ ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by
    intro μ hμ
    have hμ0 : 0 < μ := hlo.trans hμ.1
    have h1 : min ((S.f i : ℝ) * μ) s ≤ Real.exp g.η * m := by
      rcases le_total ((S.f i : ℝ) * lo) s with h | h
      · rw [m_def_15, min_eq_left h]
        calc min ((S.f i : ℝ) * μ) s ≤ (S.f i : ℝ) * μ := min_le_left _ _
          _ ≤ (S.f i : ℝ) * (lo * Real.exp g.η) := mul_le_mul_of_nonneg_left hμ.2 rational_in_zmultiples_implies_zero
          _ = Real.exp g.η * ((S.f i : ℝ) * lo) := by ring
      · rw [m_def_15, min_eq_right h]
        calc min ((S.f i : ℝ) * μ) s ≤ s := min_le_right _ _
          _ ≤ Real.exp g.η * s := le_mul_of_one_le_left hs he1
    rw [div_eq_mul_inv]
    calc (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s * μ⁻¹ ≤ (S.φ i : ℝ) * (Real.exp g.η * m) * μ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 phi_bound) (inv_nonneg.mpr hμ0.le)
      _ = ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by ring
  have h_integrable_product : IntegrableOn (fun μ : ℝ => ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹)
      (Set.Ioc lo (lo * Real.exp g.η)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.mpr (hlo.trans_le hx.1).ne')
  have hle : lo ≤ lo * Real.exp g.η := le_mul_of_one_le_right hlo.le he1
  have key : (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (2 * g.η) := by
    have hA : (S.φ i : ℝ) * m ≤ s := by nlinarith
    calc (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (Real.exp g.η - 1) :=
          mul_le_mul_of_nonneg_right hA (by linarith)
      _ ≤ s * (2 * g.η) := mul_le_mul_of_nonneg_left h_poly_ineq_3 hs
  calc ∫ μ in Set.Ioc lo (lo * Real.exp g.η), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
      ≤ ∫ μ in Set.Ioc lo (lo * Real.exp g.η), ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ :=
        setIntegral_mono_on hint h_integrable_product measurableSet_Ioc existence_special_eigenvector
    _ = ((S.φ i : ℝ) * Real.exp g.η * m) * g.η := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
          integral_inv_of_pos hlo (hlo.trans_le hle), mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
    _ ≤ g.η * S.φ i * m + 2 * g.η ^ 2 * s := by
        nlinarith [mul_le_mul_of_nonneg_left key hη.le]

theorem CoefficientData.integral_bound_on_tail_interval {g : Parameters} (S : CoefficientData g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) (i : ℕ) :
    ∫ μ in Set.Ioi (4 * hi / P), (g.scaled_indicator i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ ≤
      (if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s else 0) + 2 * g.η ^ 2 * s := by
  have hη := g.h_eta_pos_3
  rw [integral_indicator (g.measurable_set_g_interval i), Measure.restrict_restrict (g.measurable_set_g_interval i)]
  have h2 : 0 ≤ 2 * g.η ^ 2 * s := by positivity
  split_ifs with h
  · calc ∫ μ in g.scaled_indicator i ∩ Set.Ioi (4 * hi / P), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
        ≤ ∫ μ in g.scaled_indicator i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ := by
          refine setIntegral_mono_set (S.integrable_on_interval s i) ?_ Set.inter_subset_left.eventuallyLE
          refine (ae_restrict_iff' (g.measurable_set_g_interval i)).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
          simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hμ
          have hμ0 : 0 < μ := (mul_pos g.beta_pos_x (Real.exp_pos _)).trans hμ.1
          exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _)
            (le_min (mul_nonneg (Nat.cast_nonneg _) hμ0.le) hs)) hμ0.le
      _ ≤ _ := S.integral_bound_on_measure_set hs i
  · have hempty : g.scaled_indicator i ∩ Set.Ioi (4 * hi / P) = ∅ := by
      ext μ
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hμ
      simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hμ
      rw [g.exp_step_factorization i] at hμ
      push_neg at h
      obtain ⟨-, he⟩ := g.exp_eta_bounds
      have h3 : 0 ≤ 3 * hi / P := div_nonneg (by linarith) (Nat.cast_nonneg _)
      have h4 := mul_lt_mul_of_pos_right h (Real.exp_pos g.η)
      have h5 := mul_le_mul_of_nonneg_left he h3
      have reduction_coordinate_height_dichotomy : 3 * hi / P * (4 / 3) = 4 * hi / P := by ring
      linarith [hμ.2]
    rw [hempty, Measure.restrict_empty, integral_zero_measure]
    linarith

theorem CoefficientData.tail_integral_minus_correction_bound {g : Parameters} (S : CoefficientData g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) :
    (∫ μ in Set.Ioi (4 * hi / P), S.weighted_sum_phi μ * min (S.weighted_sum_f μ * μ) s / μ) - 2 * g.η * s * (g.K * g.η) ≤
      S.power_param hi s P := by
  have h_sum_elim_eq : (fun μ => S.weighted_sum_phi μ * min (S.weighted_sum_f μ * μ) s / μ) = fun μ =>
      ∑ i ∈ Finset.range g.K, (g.scaled_indicator i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ :=
    funext fun μ => S.product_decomposition_with_phase s μ
  rw [h_sum_elim_eq, integral_finset_sum _ (fun i _ =>
    ((S.integrable_on_interval s i).integrable_indicator (g.measurable_set_g_interval i)).integrableOn)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range g.K) => S.integral_bound_on_tail_interval hs hP hhi i
  rw [sub_le_iff_le_add]
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, CoefficientData.power_param, Finset.sum_filter]
  ring

end additive_combinatorics_sieve

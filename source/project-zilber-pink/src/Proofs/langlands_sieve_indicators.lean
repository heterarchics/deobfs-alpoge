module
public import Proofs.approximation_error_bounds_3

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

open additive_combinatorics_sieve.CoefficientData MeasureTheory

private def indicator_threshold (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : ℝ := if d < count_above_threshold_depth_threshold_counting B c y then 1 else 0

private def difference_indicator_over_mu (B A : ℕ) (j u w : ℝ) (a d : ℕ) : ℝ → ℝ :=
  (Set.Ioc j u).indicator fun μ =>
    (indicator_threshold B (scaled_depth_param B A a) d (μ / w) - indicator_threshold B (scaled_depth_param B A (a + 1)) d (μ / w)) / μ

private def exponential_indicator_difference (g : Parameters) (B A : ℕ) (w : ℝ) (a d i : ℕ) : ℝ :=
  indicator_threshold B (scaled_depth_param B A (a + 1)) d (g.β * Real.exp (i * g.η) / w) -
    indicator_threshold B (scaled_depth_param B A (a + 1)) d (g.β * Real.exp ((i + 1) * g.η) / w)

private def indicator_sum_function (g : Parameters) (B A : ℕ) (w : ℝ) (L I a d : ℕ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico L I, (g.scaled_indicator i).indicator (fun x => exponential_indicator_difference g B A w a d i / x) μ

private theorem antitone_of_additive_combinatorics_sieve (B : ℕ) (c : ℝ) : Antitone fun μ : ℝ => count_above_threshold_depth_threshold_counting B c μ := by
  intro μ μ' h
  unfold count_above_threshold_depth_threshold_counting
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le (antitone_in_mu_at_index B i h)⟩

private theorem measurable_scaled (B : ℕ) (c : ℝ) (d : ℕ) {w : ℝ} (hw : 0 < w) :
    Measurable fun μ : ℝ => indicator_threshold B c d (μ / w) := by
  have hmono : Antitone fun μ : ℝ => count_above_threshold_depth_threshold_counting B c (μ / w) :=
    fun x y hxy => antitone_of_additive_combinatorics_sieve B c (div_le_div_of_nonneg_right hxy hw.le)
  have hm := hmono.measurable
  unfold indicator_threshold
  exact Measurable.ite (hm (MeasurableSet.of_discrete (s := {n : ℕ | d < n}))) measurable_const
    measurable_const

private theorem bounded_zero_one_additive_combinatorics_sieve (B : ℕ) (c : ℝ) (d : ℕ) (y : ℝ) : 0 ≤ indicator_threshold B c d y ∧ indicator_threshold B c d y ≤ 1 := by
  unfold indicator_threshold
  split_ifs <;> norm_num

private theorem sum_le_additive_combinatorics_sieve (B : ℕ) (c : ℝ) (n : ℕ) (y : ℝ) :
    ∑ d ∈ Finset.Ico 1 n, indicator_threshold B c d y ≤ count_above_threshold_depth_threshold_counting B c y := by
  unfold indicator_threshold
  rw [Finset.sum_boole]
  have hsub : (Finset.Ico 1 n).filter (fun d => d < count_above_threshold_depth_threshold_counting B c y) ⊆ Finset.range (count_above_threshold_depth_threshold_counting B c y) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
    exact hd.2
  have h := Finset.card_le_card hsub
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem integrable_additive_combinatorics_sieve {B A : ℕ} {j u w : ℝ} (hj : 0 < j) (hw : 0 < w) (a d : ℕ) :
    Integrable (difference_indicator_over_mu B A j u w a d) := by
  unfold difference_indicator_over_mu
  rw [integrable_indicator_iff measurableSet_Ioc]
  have hmeas : Measurable fun μ : ℝ =>
      (indicator_threshold B (scaled_depth_param B A a) d (μ / w) - indicator_threshold B (scaled_depth_param B A (a + 1)) d (μ / w)) / μ :=
    ((measurable_scaled B _ d hw).sub (measurable_scaled B _ d hw)).div measurable_id
  refine Measure.integrableOn_of_bounded (M := j⁻¹) ?_ hmeas.aestronglyMeasurable ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ.1
    have h1 := bounded_zero_one_additive_combinatorics_sieve B (scaled_depth_param B A a) d (μ / w)
    have h2 := bounded_zero_one_additive_combinatorics_sieve B (scaled_depth_param B A (a + 1)) d (μ / w)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hμ0]
    have habs : |indicator_threshold B (scaled_depth_param B A a) d (μ / w) - indicator_threshold B (scaled_depth_param B A (a + 1)) d (μ / w)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc _ ≤ 1 / μ := div_le_div_of_nonneg_right habs hμ0.le
      _ ≤ j⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hj hμ.1.le

private theorem beta_exp_positive_additive_combinatorics_sieve (g : Parameters) (i : ℕ) : 0 < g.β * Real.exp (i * g.η) :=
  mul_pos g.beta_pos_x (Real.exp_pos _)

private theorem integrable_on_interval (g : Parameters) (i : ℕ) (c : ℝ) :
    IntegrableOn (fun x : ℝ => c / x) (g.scaled_indicator i) := by
  have hp := beta_exp_positive_additive_combinatorics_sieve g i
  have hc : ContinuousOn (fun x : ℝ => c / x)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) :=
    continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hp hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private theorem measurable_set_g_interval (g : Parameters) (i : ℕ) : MeasurableSet (g.scaled_indicator i) := measurableSet_Ioc

private theorem integrable_indicator_c_over_x (g : Parameters) (i : ℕ) (c : ℝ) :
    Integrable fun μ => (g.scaled_indicator i).indicator (fun x : ℝ => c / x) μ :=
  (integrable_indicator_iff (measurable_set_g_interval g i)).2 (integrable_on_interval g i c)

private theorem integrable_indicator_sum (g : Parameters) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    Integrable (indicator_sum_function g B A w L I a d) := by
  unfold indicator_sum_function
  exact integrable_finsetSum _ fun i _ => integrable_indicator_c_over_x g i _

private theorem coordinate_map_is_integral (g : Parameters) (i : ℕ) (c : ℝ) :
    ∫ x in g.scaled_indicator i, c / x = c * g.η := by
  have hp := beta_exp_positive_additive_combinatorics_sieve g i
  have hq : 0 < g.β * Real.exp ((i + 1) * g.η) := mul_pos g.beta_pos_x (Real.exp_pos _)
  have hpq : g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [g.h_eta_pos_3])) g.beta_pos_x.le
  unfold Parameters.scaled_indicator
  rw [← intervalIntegral.integral_of_le hpq]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp hq, mul_div_mul_left _ _ g.beta_pos_x.ne',
    ← Real.exp_sub, Real.log_exp]
  ring

private theorem integral_indicator_sum_formula (g : Parameters) (B A : ℕ) (w : ℝ) (L I a d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), indicator_sum_function g B A w L I a d μ = ∑ i ∈ Finset.Ico L I, exponential_indicator_difference g B A w a d i * g.η := by
  unfold indicator_sum_function
  rw [integral_finsetSum _ fun i _ => (integrable_indicator_c_over_x g i _).integrableOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : g.scaled_indicator i ⊆ Set.Ioi 0 := fun x hx => lt_trans (beta_exp_positive_additive_combinatorics_sieve g i) hx.1
  rw [setIntegral_indicator (measurable_set_g_interval g i), Set.inter_eq_right.2 hsub, coordinate_map_is_integral]

private theorem telescoping_sum (g : Parameters) (B A : ℕ) (w : ℝ) (a d : ℕ) {L I : ℕ} (h_l_exists : L ≤ I) :
    ∑ i ∈ Finset.Ico L I, exponential_indicator_difference g B A w a d i =
      indicator_threshold B (scaled_depth_param B A (a + 1)) d (g.β * Real.exp (L * g.η) / w) -
        indicator_threshold B (scaled_depth_param B A (a + 1)) d (g.β * Real.exp (I * g.η) / w) := by
  induction I, h_l_exists using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    unfold exponential_indicator_difference
    push_cast
    ring

private theorem double_sum_bounded (g : Parameters) (B A : ℕ) {w : ℝ} (hw : 0 < w) (a n : ℕ) {L I : ℕ}
    (h_l_exists : L ≤ I) :
    ∑ d ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Ico L I, exponential_indicator_difference g B A w a d i ≤ (four_times_b_plus_one B : ℝ) / 8 + 3 := by
  simp_rw [telescoping_sum g B A w a _ h_l_exists]
  set y := g.β * Real.exp (L * g.η) / w
  have hy : 0 < y := div_pos (beta_exp_positive_additive_combinatorics_sieve g L) hw
  have hc : 0 ≤ scaled_depth_param B A (a + 1) := by
    unfold scaled_depth_param six_log_four_b_plus_one
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (Real.log_nonneg (by unfold four_times_b_plus_one; norm_cast; omega)))) (Nat.cast_nonneg _)
  calc _ ≤ ∑ d ∈ Finset.Ico 1 n, indicator_threshold B (scaled_depth_param B A (a + 1)) d y :=
        Finset.sum_le_sum fun d _ => by linarith [(bounded_zero_one_additive_combinatorics_sieve B (scaled_depth_param B A (a + 1)) d
          (g.β * Real.exp (I * g.η) / w)).1]
    _ ≤ count_above_threshold_depth_threshold_counting B (scaled_depth_param B A (a + 1)) y := sum_le_additive_combinatorics_sieve _ _ _ _
    _ ≤ threshold_time B (scaled_depth_param B A (a + 1)) y := by
        unfold threshold_time
        exact_mod_cast le_max_right _ _
    _ ≤ _ := power_bound_U_sixty hc hy

private theorem triple_integral_sum_bounded {B A m' : ℕ} {j u w : ℝ} (hj : 0 < j) (h_j_comp_u : j ≤ u) (hw : 0 < w)
    (h_construction : four_times_b_plus_one B ≤ m') (n : ℕ) :
    ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), difference_indicator_over_mu B A j u w a d μ ≤
      m' * Real.log (u / j) := by
  have hint := fun a d => integrable_additive_combinatorics_sieve (B := B) (A := A) (u := u) hj hw a d
  have hswap : ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, ∫ μ in Set.Ioi (0 : ℝ), difference_indicator_over_mu B A j u w a d μ =
      ∫ μ in Set.Ioi (0 : ℝ), ∑ a ∈ Finset.range A, ∑ d ∈ Finset.Ico 1 n, difference_indicator_over_mu B A j u w a d μ := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => (hint a d).integrableOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun d _ => (hint a d).integrableOn]
  have hu : 0 < u := lt_of_lt_of_le hj h_j_comp_u
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : IntegrableOn (fun x : ℝ => (m' : ℝ) / x) (Set.Ioc j u) := by
    have hc : ContinuousOn (fun x : ℝ => (m' : ℝ) / x) (Set.Icc j u) :=
      continuousOn_const.div continuousOn_id fun x hx => (lt_of_lt_of_le hj hx.1).ne'
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hswap]
  calc _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc j u).indicator (fun x : ℝ => (m' : ℝ) / x) μ := by
        refine setIntegral_mono
          (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ => hint a d).integrableOn
          ((integrable_indicator_iff measurableSet_Ioc).2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure).integrableOn fun μ => ?_
        by_cases hμ : μ ∈ Set.Ioc j u
        · have hμ0 : 0 < μ := lt_trans hj hμ.1
          simp only [difference_indicator_over_mu, Set.indicator_of_mem hμ]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ hμ0.le
          have h_telescope_result : ∀ d, ∑ a ∈ Finset.range A, (indicator_threshold B (scaled_depth_param B A a) d (μ / w) -
              indicator_threshold B (scaled_depth_param B A (a + 1)) d (μ / w)) =
              indicator_threshold B (scaled_depth_param B A 0) d (μ / w) - indicator_threshold B (scaled_depth_param B A A) d (μ / w) :=
            fun d => Finset.sum_range_sub' (fun a => indicator_threshold B (scaled_depth_param B A a) d (μ / w)) A
          simp_rw [h_telescope_result]
          calc _ ≤ ∑ d ∈ Finset.Ico 1 n, indicator_threshold B (scaled_depth_param B A 0) d (μ / w) :=
                Finset.sum_le_sum fun d _ => by
                  linarith [(bounded_zero_one_additive_combinatorics_sieve B (scaled_depth_param B A A) d (μ / w)).1]
            _ ≤ count_above_threshold_depth_threshold_counting B (scaled_depth_param B A 0) (μ / w) := sum_le_additive_combinatorics_sieve _ _ _ _
            _ ≤ (four_times_b_plus_one B : ℝ) := by
                exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range _).le
            _ ≤ m' := by exact_mod_cast h_construction
        · simp [difference_indicator_over_mu, Set.indicator_of_notMem hμ]
    _ = m' * Real.log (u / j) := by
        have hsub : Set.Ioc j u ⊆ Set.Ioi 0 := fun x hx => lt_trans hj hx.1
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
          ← intervalIntegral.integral_of_le h_j_comp_u]
        simp_rw [div_eq_mul_inv]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hj hu, div_eq_mul_inv]

section
variable {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA commuting_subalgebra_def : ℕ → ℕ}

def tree_integral_energy (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) (ℓ : ℝ) (α a : Fin (2 ^ h)) (d : ℕ) : ℝ :=
  ∫ μ in Set.Ioi (0 : ℝ),
    ((weight_function_def_additive_combinatorics_sieve m (2 ^ h) k wd (r α) (lower_test_function g L m ℓ wd) (make_tile hT α a α.isLt) α a d μ : ℝ) -
      ((make_tile hT α a α.isLt).truncated_indicator_sum (iA α) d μ : ℝ)) ^ 2 / μ

private theorem tree_integral_energy_upper_bound (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) (hE : good_configuration_additive_combinatorics_sieve g L m h ℓ wd iA commuting_subalgebra_def)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) :
    tree_integral_energy hT ℓ α a d ≤
      (∫ μ in Set.Ioi (0 : ℝ), difference_indicator_over_mu (m_div_four_minus_one m) (2 ^ h) (g.beta_times_exponential L)
          (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
        ∫ μ in Set.Ioi (0 : ℝ), indicator_sum_function g (m_div_four_minus_one m) (2 ^ h) (r α * wd) L (iA α) a d μ := by
  have hj : 0 < g.beta_times_exponential L := mul_pos g.beta_pos_x (Real.exp_pos _)
  have h_case_eq_2 := hT.mem_ultraproduct_valuation_ring_iff α α.isLt
  have hw : 0 < r α * wd := mul_pos (by linarith [h_case_eq_2.1]) hT.positivity_entropy_determinant_bounds
  have h1 := integrable_additive_combinatorics_sieve (B := m_div_four_minus_one m) (A := 2 ^ h) (u := g.β * Real.exp (iA α * g.η)) hj hw a d
  have h2 := integrable_indicator_sum g (m_div_four_minus_one m) (2 ^ h) (r α * wd) L (iA α) a d
  rw [← integral_add h1.integrableOn h2.integrableOn]
  refine integral_mono_of_nonneg ?_ (h1.add h2).integrableOn ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (le_of_lt hμ)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := hμ
    beta_reduce
    by_cases log_height_bound_4 : μ ≤ g.beta_times_exponential L
    · rw [approximation_agrees_on_small_mu hR hT hE α a d hμ0 log_height_bound_4]
      have hf : difference_indicator_over_mu (m_div_four_minus_one m) (2 ^ h) (g.beta_times_exponential L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ
          = 0 := Set.indicator_of_notMem (fun h' => not_lt.2 log_height_bound_4 h'.1) _
      have ht : indicator_sum_function g (m_div_four_minus_one m) (2 ^ h) (r α * wd) L (iA α) a d μ = 0 := by
        unfold indicator_sum_function
        refine Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (fun h' => ?_) _
        have h_one_le_pow_10 : L ≤ i := (Finset.mem_Ico.1 hi).1
        have hle : g.beta_times_exponential L ≤ g.β * Real.exp (i * g.η) := by
          unfold Parameters.beta_times_exponential Parameters.exponential_eta
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast h_one_le_pow_10) g.h_eta_pos_3.le)) g.beta_pos_x.le
        exact absurd (lt_of_le_of_lt hle h'.1) (not_lt.2 log_height_bound_4)
      simp [hf, ht]
    · have beta_exp_lt_mu : g.beta_times_exponential L < μ := lt_of_not_ge log_height_bound_4
      refine (div_le_div_of_nonneg_right (approximation_error_bound_d_positive_large_mu hR hT hE α a hd beta_exp_lt_mu) hμ0.le).trans
        (le_of_eq ?_)
      rw [add_div, Finset.sum_div]
      congr 1
      · unfold difference_indicator_over_mu indicator_threshold
        by_cases h_measure_univ_ne_zero : μ ≤ g.β * Real.exp (iA α * g.η)
        · rw [Set.indicator_of_mem (show μ ∈ Set.Ioc (g.beta_times_exponential L) _ from ⟨beta_exp_lt_mu, h_measure_univ_ne_zero⟩)]
          simp [h_measure_univ_ne_zero]
        · rw [Set.indicator_of_notMem (fun h' => h_measure_univ_ne_zero h'.2)]
          simp [h_measure_univ_ne_zero]
      · unfold indicator_sum_function
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h_is_integral_9 : μ ∈ g.scaled_indicator i
        · rw [Set.indicator_of_mem h_is_integral_9, Set.indicator_of_mem h_is_integral_9, Pi.one_apply, one_mul]
          rfl
        · rw [Set.indicator_of_notMem h_is_integral_9, Set.indicator_of_notMem h_is_integral_9, zero_mul, zero_div]

theorem tree_energy_sum_bound (hR : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd)
    (hT : tiling_hypotheses g L m (2 ^ h) k wd r iA commuting_subalgebra_def) (hE : good_configuration_additive_combinatorics_sieve g L m h ℓ wd iA commuting_subalgebra_def)
    (α : Fin (2 ^ h)) :
    ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), tree_integral_energy hT ℓ α a d ≤
      m * (Real.log ((m : ℝ) * wd / g.beta_times_exponential L) + 1) + (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
  have hα := α.isLt
  have hj : 0 < g.beta_times_exponential L := mul_pos g.beta_pos_x (Real.exp_pos _)
  have h_case_eq_2 := hT.mem_ultraproduct_valuation_ring_iff α hα
  have hw : 0 < r α * wd := mul_pos (by linarith [h_case_eq_2.1]) hT.positivity_entropy_determinant_bounds
  have h_wd_eq := hT.positivity_entropy_determinant_bounds
  have fiberwise_indep := hE.1 α hα
  have h_m_le_12 : 12 ≤ m := hT.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast h_m_le_12
  have h_construction : four_times_b_plus_one (m_div_four_minus_one m) ≤ m := by
    unfold four_times_b_plus_one m_div_four_minus_one
    omega
  have h_l_exists : L ≤ iA α := (hT.tiles α hα).1
  have beta_exp_bound : g.beta_times_exponential L ≤ wd := by
    have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ (by linarith)
    exact le_trans (le_mul_of_one_le_right hj.le hp) hR.h_eta_bound_5
  have h_j_comp_u : g.beta_times_exponential L ≤ g.β * Real.exp (iA α * g.η) := by
    have weight_lt_pow8 := fiberwise_indep.2.2.1
    nlinarith
  have h_m_sq_bound : 0 < (m : ℝ) * wd / g.beta_times_exponential L := div_pos (by positivity) hj
  have nonvanishing_log_representation : Real.log (g.β * Real.exp (iA α * g.η) / g.beta_times_exponential L) ≤
      Real.log ((m : ℝ) * wd / g.beta_times_exponential L) + 1 := by
    have he : 1.3 * Real.exp g.η ≤ Real.exp 1 := by
      have h1 : Real.exp 1 = Real.exp (1 - g.η) * Real.exp g.η := by
        rw [← Real.exp_add]
        ring_nf
      have h2 : (1 - g.η) + 1 ≤ Real.exp (1 - g.η) := Real.add_one_le_exp _
      have h3 := g.eta_bound_5
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hu := fiberwise_indep.2.2.2.1
    have hle : g.β * Real.exp (iA α * g.η) / g.beta_times_exponential L ≤ (m : ℝ) * wd / g.beta_times_exponential L * Real.exp 1 := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hj.le
      calc _ ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η := hu
        _ = ((m : ℝ) * wd) * (1.3 * Real.exp g.η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    calc _ ≤ Real.log ((m : ℝ) * wd / g.beta_times_exponential L * Real.exp 1) :=
          Real.log_le_log (div_pos (lt_of_lt_of_le hj h_j_comp_u) hj) hle
      _ = _ := by rw [Real.log_mul h_m_sq_bound.ne' (Real.exp_pos _).ne', Real.log_exp]
  have first_map_eq : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      difference_indicator_over_mu (m_div_four_minus_one m) (2 ^ h) (g.beta_times_exponential L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ ≤
      m * (Real.log ((m : ℝ) * wd / g.beta_times_exponential L) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      difference_indicator_over_mu (m_div_four_minus_one m) (2 ^ h) (g.beta_times_exponential L) (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ)]
    exact (triple_integral_sum_bounded hj h_j_comp_u hw h_construction _).trans
      (mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _))
  have h_second_in_k0 : ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
      indicator_sum_function g (m_div_four_minus_one m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤
      (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3) := by
    have house_one_le_one_house_function_and_theta_polynomials : ∀ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
        indicator_sum_function g (m_div_four_minus_one m) (2 ^ h) (r α * wd) L (iA α) a d μ ≤ g.η * ((m : ℝ) / 8 + 3) := by
      intro a
      simp_rw [integral_indicator_sum_formula, ← Finset.sum_mul]
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ g.h_eta_pos_3.le
      refine (double_sum_bounded g _ _ hw _ _ h_l_exists).trans ?_
      have : (four_times_b_plus_one (m_div_four_minus_one m) : ℝ) ≤ m := by exact_mod_cast h_construction
      linarith
    calc _ ≤ ∑ _a : Fin (2 ^ h), g.η * ((m : ℝ) / 8 + 3) := Finset.sum_le_sum fun a _ => house_one_le_one_house_function_and_theta_polynomials a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  calc _ ≤ ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m),
        ((∫ μ in Set.Ioi (0 : ℝ), difference_indicator_over_mu (m_div_four_minus_one m) (2 ^ h) (g.beta_times_exponential L)
            (g.β * Real.exp (iA α * g.η)) (r α * wd) a d μ) +
          ∫ μ in Set.Ioi (0 : ℝ), indicator_sum_function g (m_div_four_minus_one m) (2 ^ h) (r α * wd) L (iA α) a d μ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun d hd =>
          tree_integral_energy_upper_bound hR hT hE α a (Finset.mem_Ico.1 hd).1
    _ = _ := by simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add first_map_eq h_second_in_k0

end

end additive_combinatorics_sieve

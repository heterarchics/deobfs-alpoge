import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.log_space_fundamental_domain
import Proofs.real_place_product_def
import Proofs.gaussian_summability_bounds
import Proofs.log_space_weight_map
import Proofs.weighted_analytic_order_sum

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private lemma fundamental_domain_measurable_mellin_transform_zeta (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (fundamental_domain_log_space K) := by
  unfold fundamental_domain_log_space
  exact ZSpan.fundamentalDomain_measurableSet _

open scoped Classical in
private lemma fundamental_domain_finite_volume_mellin_transform_zeta_3 (K : Type*) [Field K] [NumberField K] :
    volume (fundamental_domain_log_space K) < ⊤ := by
  unfold fundamental_domain_log_space
  exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

private lemma real_place_product_continuous (A : Finset {v : InfinitePlace K // v.IsReal}) :
    Continuous fun y : logSpace K ↦ real_place_exp_product A y :=
  Complex.continuous_ofReal.comp
    (continuous_finsetProd _ fun v _ ↦ Real.continuous_exp.comp ((log_map_continuous v.1).div_const 2))

private lemma scaled_real_place_product_continuous (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K) :
    Continuous fun p : ℝ × logSpace K ↦ real_place_product_times_gaussian A a (fun v ↦ p.1 * log_space_weight_exp p.2 v) := by
  simp only [real_place_product_times_gaussian, log_space_weight_exp]
  exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_finsetSum _ fun v _ ↦ (continuous_const.mul
      (continuous_fst.mul (Real.continuous_exp.comp ((log_map_continuous v).comp continuous_snd)))).mul
        continuous_const))).neg))

private lemma real_place_product_norm_bound (A : Finset {v : InfinitePlace K // v.IsReal}) (R : ℝ)
    (y : logSpace K) (hy : ∀ v, |log_space_weight y v| ≤ R) :
    ‖real_place_exp_product A y‖ ≤ Real.exp (R / 2) ^ A.card := by
  rw [real_place_exp_product, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hy v.1)).2])

private lemma weighted_product_pointwise_bound (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (a : K) (δ : ℝ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖w a * real_place_product_times_gaussian A a Y‖ ≤ B * ‖real_place_product_times_gaussian A a (fun _ ↦ δ)‖ := by
  rw [norm_mul]
  exact mul_le_mul (hw a) (gaussian_sum_norm_antitone A a _ _ hY) (norm_nonneg _)
    ((norm_nonneg _).trans (hw a))

private lemma weighted_series_summable (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    Summable fun a : (S : Set K) ↦ ‖w a * real_place_product_times_gaussian A (a : K) Y‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ weighted_product_pointwise_bound A w B hw a δ Y hY)
    ((summable_mixed_embedding_norm S hS A _ fun _ ↦ hδ).mul_left B)

private lemma weighted_series_norm_bound (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖average_gap (S : Set K) w A Y‖ ≤ B * ∑' a : (S : Set K), ‖real_place_product_times_gaussian A (a : K) (fun _ ↦ δ)‖ := by
  rw [as_tsum_x, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (weighted_series_summable S hS w B hw A δ hδ Y hY)).trans
    (Summable.tsum_le_tsum (fun a ↦ weighted_product_pointwise_bound A w B hw a δ Y hY)
      (weighted_series_summable S hS w B hw A δ hδ Y hY)
      ((summable_mixed_embedding_norm S hS A _ fun _ ↦ hδ).mul_left B))

private lemma weighted_series_continuous_on (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) :
    ContinuousOn (fun p : ℝ × logSpace K ↦
        real_place_exp_product A p.2 * average_gap (S : Set K) w A (fun v ↦ p.1 * log_space_weight_exp p.2 v))
      {p | ∀ v, δ ≤ p.1 * log_space_weight_exp p.2 v} := by
  refine ((real_place_product_continuous A).comp continuous_snd).continuousOn.mul ?_
  simp_rw [as_tsum_x]
  refine continuousOn_tsum (u := fun a : (S : Set K) ↦ B * ‖real_place_product_times_gaussian A (a : K) (fun _ ↦ δ)‖)
    (fun a ↦ (continuous_const.mul (scaled_real_place_product_continuous A (a : K))).continuousOn)
    ((summable_mixed_embedding_norm S hS A _ fun _ ↦ hδ).mul_left B) ?_
  intro a p hp
  exact weighted_product_pointwise_bound A w B hw a δ _ hp

private lemma empty_set_product_identity (w : K → ℂ) (y : logSpace K)
    (Y : InfinitePlace K → ℝ) :
    real_place_exp_product (∅ : Finset {v : InfinitePlace K // v.IsReal}) y * (w 0 * real_place_product_times_gaussian ∅ 0 Y) = w 0 := by
  simp [real_place_exp_product, real_place_product_times_gaussian]

private lemma partial_sum_times_constant_vanishes (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hA : A ≠ ∅) (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    real_place_exp_product A y * (w 0 * real_place_product_times_gaussian A 0 Y) = 0 := by
  obtain ⟨v, boolean_component_weight⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  have h0 : (∏ v ∈ A, ((embedding_of_isReal v.2 (0 : K) : ℝ) : ℂ)) = 0 :=
    Finset.prod_eq_zero boolean_component_weight (by simp)
  simp [real_place_product_times_gaussian, h0, hA]

omit [NumberField K] in
private lemma summable_nonzero_elements_of_fractional_ideal (S : FractionalIdeal (𝓞 K)⁰ K) (g : K → ℝ)
    (hg : Summable fun a : (S : Set K) ↦ g a) :
    Summable fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦ g a :=
  hg.comp_injective (i := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K)))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma partial_sum_decomposition_mellin_transform_zeta (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (Y : InfinitePlace K → ℝ)
    (hsum : Summable fun a : (S : Set K) ↦ w a * real_place_product_times_gaussian A (a : K) Y) :
    average_gap (S : Set K) w A Y - w 0 * real_place_product_times_gaussian A 0 Y =
      ∑' a : {b : K // b ∈ S ∧ b ≠ 0}, w a * real_place_product_times_gaussian A (a : K) Y := by
  classical
  have h0 : (0 : K) ∈ (S : Set K) := S.zero_mem
  rw [as_tsum_x, hsum.tsum_eq_add_tsum_ite ⟨0, h0⟩, add_sub_cancel_left]
  have hi : Function.Injective
      (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K))) :=
    fun x y h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [← hi.tsum_eq (f := fun n : (S : Set K) ↦
    if n = ⟨0, h0⟩ then 0 else w n * real_place_product_times_gaussian A (n : K) Y)]
  · refine tsum_congr fun b ↦ ?_
    rw [if_neg]
    intro h
    exact b.2.2 (congrArg Subtype.val h)
  · intro a ha
    by_cases h : a = ⟨0, h0⟩
    · simp [Function.mem_support, h] at ha
    · exact ⟨⟨a.1, a.2, fun h' ↦ h (Subtype.ext h')⟩, rfl⟩

open scoped Classical in
theorem epstein_zeta_continuity (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ContinuousOn (weighted_integral_over_fundamental_domain (S : Set K) w A) (Set.Ioi 0) := by
  obtain ⟨R, hR⟩ := log_map_bounded (K := K)
  have hF := fundamental_domain_measurable_mellin_transform_zeta K
  have : IsFiniteMeasure (volume.restrict (fundamental_domain_log_space K)) :=
    isFiniteMeasure_restrict.mpr (fundamental_domain_finite_volume_mellin_transform_zeta_3 K).ne
  have ideal_restriction_norm_bound : ∀ y ∈ fundamental_domain_log_space K, ∀ v, Real.exp (-R) ≤ log_space_weight_exp y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  intro t₀ ht₀
  have h_t0_le_quarter : (0 : ℝ) < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt (fun t ↦ ∫ y in fundamental_domain_log_space K,
    real_place_exp_product A y * average_gap (S : Set K) w A (fun v ↦ t * log_space_weight_exp y v)) t₀
  set δ := t₀ / 2 * Real.exp (-R) with h_det_eq_6
  have hδ : 0 < δ := by positivity
  have hmem : ∀ t, t₀ / 2 < t → ∀ y ∈ fundamental_domain_log_space K,
      (t, y) ∈ {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * log_space_weight_exp p.2 v} := by
    intro t ht y hy v
    exact mul_le_mul ht.le (ideal_restriction_norm_bound y hy v) (Real.exp_pos _).le (by linarith)
  have hcont := weighted_series_continuous_on S hS w B hw A δ hδ
  have hnhds : ∀ᶠ t in nhds t₀, t₀ / 2 < t := Ioi_mem_nhds (by linarith)
  apply continuousAt_of_dominated (bound := fun _ ↦ Real.exp (R / 2) ^ A.card *
    (B * ∑' a : (S : Set K), ‖real_place_product_times_gaussian A (a : K) (fun _ ↦ δ)‖))
  · filter_upwards [hnhds] with t ht
    refine ContinuousOn.aestronglyMeasurable ?_ hF
    have h2 : ContinuousOn (fun y : logSpace K ↦
        real_place_exp_product A y * average_gap (S : Set K) w A (fun v ↦ t * log_space_weight_exp y v)) (fundamental_domain_log_space K) := by
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (fundamental_domain_log_space K)
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * log_space_weight_exp p.2 v} := fun y hy ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h2
  · filter_upwards [hnhds] with t ht
    refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (real_place_product_norm_bound A R y (hR y hy))
      (weighted_series_norm_bound S hS w B hw A δ hδ _ (hmem t ht y hy)) (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    have h1 : ContinuousOn (fun t : ℝ ↦
        real_place_exp_product A y * average_gap (S : Set K) w A (fun v ↦ t * log_space_weight_exp y v)) (Set.Ioi (t₀ / 2)) := by
      have hg : Continuous fun t : ℝ ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_id.prodMk continuous_const
      have hmaps : Set.MapsTo (fun t : ℝ ↦ ((t, y) : ℝ × logSpace K)) (Set.Ioi (t₀ / 2))
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * log_space_weight_exp p.2 v} := fun t ht ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h1.continuousAt (Ioi_mem_nhds (by linarith))

open scoped Classical in
theorem epstein_zeta_exponential_decay (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      ‖weighted_integral_over_fundamental_domain (S : Set K) w A t - trivial_case_value K w A‖ ≤ C * Real.exp (-c * t) := by
  obtain ⟨R, hR⟩ := log_map_bounded (K := K)
  have hF := fundamental_domain_measurable_mellin_transform_zeta K
  have hvol := fundamental_domain_finite_volume_mellin_transform_zeta_3 K
  have : IsFiniteMeasure (volume.restrict (fundamental_domain_log_space K)) := isFiniteMeasure_restrict.mpr hvol.ne
  have ideal_restriction_norm_bound : ∀ y ∈ fundamental_domain_log_space K, ∀ v, Real.exp (-R) ≤ log_space_weight_exp y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw 0)
  obtain ⟨C, c, hc, hC⟩ := exponential_decay_fractional_ideal_sum S hS A (Real.exp (-R)) (Real.exp_pos _)
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℂ, (∀ y Y, real_place_exp_product A y * (w 0 * real_place_product_times_gaussian A 0 Y) = k) ∧
      trivial_case_value K w A = ∫ _ in fundamental_domain_log_space K, k := by
    by_cases hA : A = ∅
    · subst hA
      refine ⟨w 0, fun y Y ↦ empty_set_product_identity w y Y, ?_⟩
      rw [setIntegral_const, Complex.real_smul, Measure.real]
      simp [trivial_case_value, mul_comm]
    · refine ⟨0, fun y Y ↦ partial_sum_times_constant_vanishes w A hA y Y, ?_⟩
      simp [trivial_case_value, hA]
  refine ⟨Real.exp (R / 2) ^ A.card * (B * C) * volume.real (fundamental_domain_log_space K), c, hc, fun t ht ↦ ?_⟩
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by linarith
  have hmem : ∀ y ∈ fundamental_domain_log_space K, ∀ v, Real.exp (-R) ≤ t * log_space_weight_exp y v := fun y hy v ↦ by
    have := ideal_restriction_norm_bound y hy v
    nlinarith [Real.exp_pos (-R)]
  have hint : Integrable (fun y : logSpace K ↦
      real_place_exp_product A y * average_gap (S : Set K) w A (fun v ↦ t * log_space_weight_exp y v))
      (volume.restrict (fundamental_domain_log_space K)) := by
    refine Integrable.of_bound ?_ (Real.exp (R / 2) ^ A.card *
      (B * ∑' a : (S : Set K), ‖real_place_product_times_gaussian A (a : K) (fun _ ↦ Real.exp (-R))‖)) ?_
    · have hcont := weighted_series_continuous_on S hS w B hw A (Real.exp (-R)) (Real.exp_pos _)
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (fundamental_domain_log_space K)
          {p : ℝ × logSpace K | ∀ v, Real.exp (-R) ≤ p.1 * log_space_weight_exp p.2 v} :=
        fun y hy ↦ hmem y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3.aestronglyMeasurable hF
    · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (real_place_product_norm_bound A R y (hR y hy))
        (weighted_series_norm_bound S hS w B hw A _ (Real.exp_pos _) _ (hmem y hy)) (norm_nonneg _)
        (by positivity)
  have existence_special_eigenvector : ∀ y ∈ fundamental_domain_log_space K,
      ‖real_place_exp_product A y * average_gap (S : Set K) w A (fun v ↦ t * log_space_weight_exp y v) - k‖ ≤
        Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) := by
    intro y hy
    set Y : InfinitePlace K → ℝ := fun v ↦ t * log_space_weight_exp y v with h_y_def_4
    have h_dot_product_pos : ∀ v, 0 < Y v := fun v ↦ mul_pos height_of_finite_family_nonneg (Real.exp_pos _)
    have hsN := weighted_series_summable S hS w B hw A _ (Real.exp_pos _) Y (hmem y hy)
    rw [← hk y Y, ← mul_sub, partial_sum_decomposition_mellin_transform_zeta S w A Y hsN.of_norm, norm_mul]
    refine mul_le_mul (real_place_product_norm_bound A R y (hR y hy)) ?_ (norm_nonneg _) (by positivity)
    have hs1 := summable_nonzero_elements_of_fractional_ideal S (fun a ↦ ‖w a * real_place_product_times_gaussian A a Y‖) hsN
    have pfaffian_as_determinant_of_submatrix := summable_nonzero_elements_of_fractional_ideal S (fun a ↦ ‖real_place_product_times_gaussian A a Y‖)
      (summable_mixed_embedding_norm S hS A Y h_dot_product_pos)
    refine (norm_tsum_le_tsum_norm hs1).trans ?_
    refine (Summable.tsum_le_tsum (g := fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      B * ‖real_place_product_times_gaussian A (a : K) Y‖) (fun a ↦ ?_) hs1 (pfaffian_as_determinant_of_submatrix.mul_left B)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hC (log_space_weight_exp y) (ideal_restriction_norm_bound y hy) t ht) hB
  have heq : weighted_integral_over_fundamental_domain (S : Set K) w A t - trivial_case_value K w A = ∫ y in fundamental_domain_log_space K,
      (real_place_exp_product A y * average_gap (S : Set K) w A (fun v ↦ t * log_space_weight_exp y v) - k) := by
    rw [hk', integral_sub hint (integrable_const k)]
    rfl
  rw [heq]
  calc _ ≤ Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) *
        volume.real (fundamental_domain_log_space K) := norm_setIntegral_le_of_norm_le_const hvol existence_special_eigenvector
    _ = _ := by ring

end mellin_transform_zeta

end invariant_function_structure

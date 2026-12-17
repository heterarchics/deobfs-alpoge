module

public import Proofs.weighted_grid_sum_defs
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds.kernel_function_bounds

open MeasureTheory

variable {G : Type*}

theorem measurable_partial_sum (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (stepped_function_value η ψ s) := by
  unfold stepped_function_value
  exact Measurable.ite measurableSet_Ici
    (measurable_from_nat.comp (Measurable.nat_floor ((measurable_id.sub_const _).div_const _)))
    measurable_const

theorem partial_sum_bounded (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (B : ℝ) {u : ℝ} (hu : u ≤ B) :
    |stepped_function_value η ψ s u| ≤ ∑ k ∈ Finset.range (⌊|B - s * η| / |η|⌋₊ + 1), |ψ k| := by
  unfold stepped_function_value
  split_ifs with h
  · refine Finset.single_le_sum (f := fun k => |ψ k|) (fun k _ => abs_nonneg _) ?_
    rw [Finset.mem_range, Nat.lt_add_one_iff]
    refine Nat.floor_le_floor ?_
    rcases lt_trichotomy η 0 with hη | hη | hη
    · have h1 : (u - s * η) / η ≤ 0 := div_nonpos_iff.mpr (Or.inl ⟨by linarith, hη.le⟩)
      exact h1.trans (by positivity)
    · simp [hη]
    · rw [abs_of_pos hη]
      exact (div_le_div_of_nonneg_right (by linarith) hη.le).trans
        (div_le_div_of_nonneg_right (le_abs_self _) hη.le)
  · rw [abs_zero]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _

theorem kernel_function_nonneg {η : ℝ} {ψ : ℕ → ℝ} (hψ : ∀ k, 0 ≤ ψ k) (s : ℕ) (u : ℝ) :
    0 ≤ stepped_function_value η ψ s u := by
  unfold stepped_function_value
  split_ifs
  · exact hψ _
  · exact le_rfl

theorem group_kernel_function_measurable (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (h_intro_28 : G) (n s : ℕ) (τ : G) :
    Measurable (single_element_indicator_function_bump_function_integral_bounds η φ h_intro_28 n s τ) := by
  by_cases h : h_intro_28 = τ
  · have e : single_element_indicator_function_bump_function_integral_bounds η φ h_intro_28 n s τ = stepped_function_value η (φ τ ⌊(s : ℝ) * η⌋₊ n) s := by
      funext u; simp [single_element_indicator_function_bump_function_integral_bounds, h]
    rw [e]; exact measurable_partial_sum _ _ _
  · have e : single_element_indicator_function_bump_function_integral_bounds η φ h_intro_28 n s τ = fun _ => 0 := by
      funext u; simp [single_element_indicator_function_bump_function_integral_bounds, h]
    rw [e]; exact measurable_const

theorem group_kernel_function_bounded (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (h_intro_28 : G) (n s : ℕ) (τ : G) (B : ℝ) :
    ∃ C : ℝ, ∀ u ≤ B, |single_element_indicator_function_bump_function_integral_bounds η φ h_intro_28 n s τ u| ≤ C := by
  refine ⟨∑ k ∈ Finset.range (⌊|B - s * η| / |η|⌋₊ + 1), |φ τ ⌊(s : ℝ) * η⌋₊ n k|, fun u hu => ?_⟩
  by_cases h : h_intro_28 = τ
  · simp only [single_element_indicator_function_bump_function_integral_bounds, h, ite_true]
    exact partial_sum_bounded _ _ _ _ hu
  · simp only [single_element_indicator_function_bump_function_integral_bounds, h, ite_false, abs_zero]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _

theorem finite_sum_uniform_bound {ι : Type*} (s : Finset ι) (h : ι → ℝ → ℝ) (B : ℝ)
    (hb : ∀ i ∈ s, ∃ C : ℝ, ∀ u ≤ B, |h i u| ≤ C) : ∃ C : ℝ, ∀ u ≤ B, |∑ i ∈ s, h i u| ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun u _ => by simp⟩
  | @insert a s ha ih =>
    obtain ⟨C1, spectrum_map_comp⟩ := hb a (Finset.mem_insert_self a s)
    obtain ⟨galois_ring_of_integers, implication_chain⟩ := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    refine ⟨C1 + galois_ring_of_integers, fun u hu => ?_⟩
    rw [Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (add_le_add (spectrum_map_comp u hu) (implication_chain u hu))

theorem interval_integrable_bounded {f : ℝ → ℝ} (hf : Measurable f) {T C : ℝ}
    (hC : ∀ u ∈ Set.uIcc 0 T, |f u| ≤ C) : IntervalIntegrable f volume 0 T := by
  refine IntegrableOn.intervalIntegrable ?_
  refine Measure.integrableOn_of_bounded (M := C) isCompact_uIcc.measure_lt_top.ne
    hf.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIcc).mpr (Filter.Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs]
  exact hC u hu

theorem uIcc_abs_bound {T u : ℝ} (hu : u ∈ Set.uIcc 0 T) : u ≤ |T| ∧ -u ≤ |T| := by
  rcases Set.mem_uIcc.mp hu with h | h
  · exact ⟨h.2.trans (le_abs_self T), by linarith [abs_nonneg T]⟩
  · exact ⟨h.2.trans (abs_nonneg T), by linarith [neg_abs_le T]⟩

theorem interval_integrable_shifted_product_exp_kernel_function_bounds {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {T C D d : ℝ} (hd : 0 ≤ d) (hC : ∀ u ≤ |T|, |f u| ≤ C) (hD : ∀ u ≤ |T|, |g u| ≤ D) :
    IntervalIntegrable (fun u => f (u - d) * g u * Real.exp (-u)) volume 0 T := by
  refine interval_integrable_bounded (C := C * D * Real.exp |T|) (by fun_prop) fun u hu => ?_
  have hu' := uIcc_abs_bound hu
  rw [abs_mul, abs_mul, Real.abs_exp]
  have h1 := hC (u - d) (by linarith [hu'.1])
  have h2 := hD u hu'.1
  have h3 : Real.exp (-u) ≤ Real.exp |T| := Real.exp_le_exp.mpr hu'.2
  have valuation_compat_3 : 0 ≤ C := (abs_nonneg _).trans h1
  have hD0 : 0 ≤ D := (abs_nonneg _).trans h2
  exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) valuation_compat_3) h3 (Real.exp_pos _).le (mul_nonneg valuation_compat_3 hD0)

theorem interval_integrable_mul_exp_neg {f : ℝ → ℝ} (hf : Measurable f) {T : ℝ}
    (hb : ∃ C : ℝ, ∀ u ≤ |T|, |f u| ≤ C) :
    IntervalIntegrable (fun u => f u * Real.exp (-u)) volume 0 T := by
  obtain ⟨C, hC⟩ := hb
  refine interval_integrable_bounded (C := C * Real.exp |T|) (by fun_prop) fun u hu => ?_
  have hu' := uIcc_abs_bound hu
  rw [abs_mul, Real.abs_exp]
  have h1 := hC u hu'.1
  exact mul_le_mul h1 (Real.exp_le_exp.mpr hu'.2) (Real.exp_pos _).le ((abs_nonneg _).trans h1)

theorem interval_integrable_of_eventually_bounded {f : ℝ → ℝ} (hf : Measurable f) {T : ℝ}
    (hb : ∃ C : ℝ, ∀ u ≤ |T|, |f u| ≤ C) : IntervalIntegrable f volume 0 T := by
  obtain ⟨C, hC⟩ := hb
  exact interval_integrable_bounded hf fun u hu => hC u (uIcc_abs_bound hu).1

variable [Fintype G]

theorem transform_additive_finset {ι : Type*} (s : Finset ι) (T : ℝ) (Y : ι → G → ℝ → ℝ)
    (hm : ∀ i ∈ s, ∀ τ, Measurable (Y i τ))
    (hb : ∀ i ∈ s, ∀ τ, ∃ C : ℝ, ∀ u ≤ |T|, |Y i τ u| ≤ C) :
    weighted_integral_sum_spectral_character_approximation T (fun τ u => ∑ i ∈ s, Y i τ u) = ∑ i ∈ s, weighted_integral_sum_spectral_character_approximation T (Y i) := by
  unfold weighted_integral_sum_spectral_character_approximation
  beta_reduce
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum fun i hi => interval_integrable_mul_exp_neg (hm i hi τ) (hb i hi τ)

theorem transform2_additive_finset {ι : Type*} (s : Finset ι) (T : ℝ) (Y : ι → G → ℝ → ℝ)
    (hm : ∀ i ∈ s, ∀ τ, Measurable (Y i τ))
    (hb : ∀ i ∈ s, ∀ τ, ∃ C : ℝ, ∀ u ≤ |T|, |Y i τ u| ≤ C) :
    top_val T (fun τ u => ∑ i ∈ s, Y i τ u) = ∑ i ∈ s, top_val T (Y i) := by
  unfold top_val
  beta_reduce
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact intervalIntegral.integral_finsetSum fun i hi => interval_integrable_of_eventually_bounded (hm i hi τ) (hb i hi τ)

theorem scalar_mul_kernel_function_bounds_2 (T c : ℝ) (Y : G → ℝ → ℝ) :
    weighted_integral_sum_spectral_character_approximation T (fun τ u => c * Y τ u) = c * weighted_integral_sum_spectral_character_approximation T Y := by
  unfold weighted_integral_sum_spectral_character_approximation
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  ring

theorem smul_bump_function_integral_bounds (T c : ℝ) (Y : G → ℝ → ℝ) :
    top_val T (fun τ u => c * Y τ u) = c * top_val T Y := by
  unfold top_val
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact intervalIntegral.integral_const_mul _ _

theorem sign_of_nonneg (T : ℝ) (Y : G → ℝ → ℝ) (hY : ∀ τ u, 0 ≤ Y τ u) :
    0 ≤ weighted_integral_sum_spectral_character_approximation T Y * top_val T Y ∧ (0 ≤ T → 0 ≤ weighted_integral_sum_spectral_character_approximation T Y ∧ 0 ≤ top_val T Y) ∧
      (T ≤ 0 → weighted_integral_sum_spectral_character_approximation T Y ≤ 0 ∧ top_val T Y ≤ 0) := by
  have hpos : 0 ≤ T → 0 ≤ weighted_integral_sum_spectral_character_approximation T Y ∧ 0 ≤ top_val T Y := fun hT =>
    ⟨Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ =>
        mul_nonneg (hY τ u) (Real.exp_pos _).le,
      Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ => hY τ u⟩
  have hneg : T ≤ 0 → weighted_integral_sum_spectral_character_approximation T Y ≤ 0 ∧ top_val T Y ≤ 0 := fun hT => by
    refine ⟨Finset.sum_nonpos fun τ _ => ?_, Finset.sum_nonpos fun τ _ => ?_⟩
    · rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hT fun u _ => mul_nonneg (hY τ u) (Real.exp_pos _).le
    · rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hT fun u _ => hY τ u
  refine ⟨?_, hpos, hneg⟩
  rcases le_total 0 T with hT | hT
  · exact mul_nonneg (hpos hT).1 (hpos hT).2
  · exact mul_nonneg_of_nonpos_of_nonpos (hneg hT).1 (hneg hT).2

end spectral_character_approximation.bump_function_integral_bounds.kernel_function_bounds

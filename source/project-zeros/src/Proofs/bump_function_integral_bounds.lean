module

public import Proofs.weighted_grid_sum_defs
public import Proofs.measurable_step_approx
public import Proofs.weighted_sum_exponential_bound
public import Proofs.cutoff_function_variation
public import Proofs.integral_variance_bound
public import Proofs.exponential_sum_weighted_bound
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds

open MeasureTheory

theorem bump_function_properties_bump_function_integral_bounds {η β a Δ : ℝ} (hη : 0 < η) (h_vanishing : η ≤ β) (h_beta_le_delta : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (psi_zero_eq : ∀ k, 0 ≤ ψ k)
    (h_vanish_3 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    Measurable (weighted_exp_sum_over_grid η β a Δ ψ) ∧
      (∀ u, 0 ≤ weighted_exp_sum_over_grid η β a Δ ψ u ∧ weighted_exp_sum_over_grid η β a Δ ψ u ≤ partial_sum_up_to_beta η β ψ) ∧
      (∀ u, u ∉ Set.Ico a (a + Δ) → weighted_exp_sum_over_grid η β a Δ ψ u = 0) ∧
      (∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
        (1 - β) * partial_sum_up_to_beta η β ψ ≤ weighted_exp_sum_over_grid η β a Δ ψ u) ∧
      eVariationOn (weighted_exp_sum_over_grid η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * partial_sum_up_to_beta η β ψ) ∧
      partial_sum_up_to_beta η β ψ * Δ / 8 ≤ ∫ u in a..a + Δ, weighted_exp_sum_over_grid η β a Δ ψ u ∧
      ∫ u in a..a + Δ, |weighted_exp_sum_over_grid η β a Δ ψ u - (∫ v in a..a + Δ, weighted_exp_sum_over_grid η β a Δ ψ v) / Δ| ≤
        64 * β / Δ * ∫ v in a..a + Δ, weighted_exp_sum_over_grid η β a Δ ψ v ∧
      ∑ s ∈ finset_grid_indices η β a Δ, Real.exp ((s : ℝ) * η / 2) ≤ Δ / η * Real.exp ((a + Δ) / 2) := by
  obtain ⟨hm, hb, hsupp⟩ := weighted_sum_exponential_bounds.bump_function_properties_weighted_sum_exponential_bounds hη h_vanishing h_beta_le_delta hΔ ha psi_zero_eq h_vanish_3
  have ideal_restriction_norm_bound : ∀ u, a + β ≤ u → u ≤ a + Δ - β - η →
      (1 - β) * partial_sum_up_to_beta η β ψ ≤ weighted_exp_sum_over_grid η β a Δ ψ u := fun u h1 h2 =>
    weighted_sum_exponential_bounds.weighted_sum_lower_bound_weighted_sum_exponential_bounds hη h_vanishing h_beta_le_delta hΔ ha psi_zero_eq h_vanish_3 u h1 h2
  obtain ⟨m1, double_poly_map⟩ := weighted_sum_exponential_bounds.integral_lower_and_variance_bound hη h_vanishing h_beta_le_delta hΔ hm (fun u => (hb u).1)
    (fun u => (hb u).2) ideal_restriction_norm_bound
  exact ⟨hm, hb, hsupp, ideal_restriction_norm_bound, weighted_sum_exponential_bounds.eVariation_bound hη h_vanishing h_beta_le_delta hΔ ha psi_zero_eq h_vanish_3, m1, double_poly_map,
    weighted_sum_exponential_bounds.exponential_sum_bound_weighted_sum_exponential_bounds hη h_vanishing h_beta_le_delta ha⟩

theorem integral_monotonicity_nonneg {f g : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hg : Integrable g) (h0 : ∀ u, 0 ≤ f u) (hfg : ∀ u, f u ≤ g u) (T : ℝ) :
    ∫ u in (0 : ℝ)..T, f u ≤ ∫ u, g u := by
  have hfi : Integrable f := hg.mono' hf (Filter.Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 u)]; exact hfg u)
  rcases le_or_gt 0 T with hT | hT
  · rw [intervalIntegral.integral_of_le hT]
    calc ∫ u in Set.Ioc 0 T, f u ≤ ∫ u in Set.Ioc 0 T, g u :=
          setIntegral_mono hfi.integrableOn hg.integrableOn hfg
      _ ≤ ∫ u, g u := setIntegral_le_integral hg
          (Filter.Eventually.of_forall fun u => (h0 u).trans (hfg u))
  · rw [intervalIntegral.integral_of_ge hT.le]
    have := setIntegral_nonneg (μ := volume) (s := Set.Ioc T 0) measurableSet_Ioc
      (fun u _ => h0 u)
    have := integral_nonneg (μ := volume) fun u => (h0 u).trans (hfg u)
    linarith

theorem partial_sum_bound_by_finite_indicator {η β : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} (psi_zero_eq : ∀ k, 0 ≤ ψ k)
    (h_vanish_3 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (s : ℕ) (u : ℝ) :
    stepped_function_value η ψ s u ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u := by
  have hG : 0 ≤ ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
      (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u :=
    Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => psi_zero_eq k) _
  unfold stepped_function_value
  split_ifs with hu
  · set j := ⌊(u - (s : ℝ) * η) / η⌋₊ with hj
    by_cases h_abs_val_pos : ψ j = 0
    · rw [h_abs_val_pos]; exact hG
    have h_j_eta_bound : ((j : ℝ) + 1) * η ≤ β := not_lt.1 fun h => h_abs_val_pos (h_vanish_3 j h)
    have hq : 0 ≤ (u - (s : ℝ) * η) / η := div_nonneg (by linarith) hη.le
    have h_power_eq_3 : j ∈ Finset.range (⌊β / η⌋₊ + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      rw [le_div_iff₀ hη]; nlinarith
    have hmem : u ∈ Set.Ico (((s : ℝ) + j) * η) (((s : ℝ) + j + 1) * η) := by
      have h1 : (j : ℝ) ≤ (u - (s : ℝ) * η) / η := Nat.floor_le hq
      have h2 : (u - (s : ℝ) * η) / η < j + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hη] at h1; rw [div_lt_iff₀ hη] at h2
      constructor <;> nlinarith
    calc ψ j = (Set.Ico (((s : ℝ) + j) * η) (((s : ℝ) + j + 1) * η)).indicator (fun _ => ψ j) u :=
          (Set.indicator_of_mem hmem (fun _ => ψ j)).symm
      _ ≤ _ := Finset.single_le_sum (f := fun k : ℕ =>
          (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u)
          (fun k _ => Set.indicator_nonneg (fun _ _ => psi_zero_eq k) _) h_power_eq_3
  · exact hG

theorem support_and_integral_bounds_for_step {η β a Δ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) {ψ : ℕ → ℝ}
    (psi_zero_eq : ∀ k, 0 ≤ ψ k) (h_vanish_3 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) {s : ℕ}
    (hs : s ∈ finset_grid_indices η β a Δ) {T : ℝ} (hT : a + Δ ≤ T) :
    (∀ u, stepped_function_value η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β) ∧
      (∀ u, 0 ≤ stepped_function_value η ψ s u) ∧
      ∫ u in (0 : ℝ)..T, stepped_function_value η ψ s u ≤ η * partial_sum_up_to_beta η β ψ ∧
      ∫ u in (0 : ℝ)..T, stepped_function_value η ψ s u * Real.exp (-u) ≤
        Real.exp (-((s : ℝ) * η)) * (η * partial_sum_up_to_beta η β ψ) := by
  have hsupp : ∀ u, stepped_function_value η ψ s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < (s : ℝ) * η + β := by
    intro u hu
    unfold stepped_function_value at hu
    split_ifs at hu with h
    · refine ⟨h, ?_⟩
      have h_j_eta_bound : ((⌊(u - (s : ℝ) * η) / η⌋₊ : ℝ) + 1) * η ≤ β :=
        not_lt.1 fun h' => hu (h_vanish_3 _ h')
      have h2 : (u - (s : ℝ) * η) / η < ⌊(u - (s : ℝ) * η) / η⌋₊ + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hη] at h2
      linarith
    · exact absurd rfl hu
  have hnn : ∀ u, 0 ≤ stepped_function_value η ψ s u := fun u => by
    unfold stepped_function_value
    split_ifs
    · exact psi_zero_eq _
    · exact le_rfl
  have preservation : Measurable (stepped_function_value η ψ s) := by
    show Measurable fun u => if (s : ℝ) * η ≤ u then ψ ⌊(u - s * η) / η⌋₊ else 0
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((measurable_from_nat (f := ψ)).comp
        (Measurable.comp (Nat.measurable_floor (R := ℝ))
          ((measurable_id.sub_const _).div_const _))) measurable_const
  let G : ℝ → ℝ := fun u => ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
    (Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k) u
  have h_g_le_k : ∀ k : ℕ, Integrable
      ((Set.Ico (((s : ℝ) + k) * η) (((s : ℝ) + k + 1) * η)).indicator (fun _ => ψ k)) :=
    fun k => (integrableOn_const (by simp [Real.volume_Ico])).integrable_indicator
      measurableSet_Ico
  have coeff_zero_ne : Integrable G := integrable_finsetSum _ fun k _ => h_g_le_k k
  have h_integrable_on_2 : ∫ u, G u = η * partial_sum_up_to_beta η β ψ := by
    rw [integral_finsetSum _ fun k _ => h_g_le_k k]
    simp only [integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
    unfold partial_sum_up_to_beta
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.volume_real_Ico_of_le (by nlinarith)]
    ring
  have hle := partial_sum_bound_by_finite_indicator hη psi_zero_eq h_vanish_3 s
  refine ⟨hsupp, hnn, ?_, ?_⟩
  · rw [← h_integrable_on_2]
    exact integral_monotonicity_nonneg preservation.aestronglyMeasurable coeff_zero_ne hnn hle T
  · rw [← h_integrable_on_2, ← integral_const_mul]
    refine integral_monotonicity_nonneg (f := fun u => stepped_function_value η ψ s u * Real.exp (-u))
      (preservation.mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
      (coeff_zero_ne.const_mul _) (fun u => mul_nonneg (hnn u) (Real.exp_pos _).le) (fun u => ?_) T
    show stepped_function_value η ψ s u * Real.exp (-u) ≤ Real.exp (-((s : ℝ) * η)) * G u
    by_cases hc : stepped_function_value η ψ s u = 0
    · rw [hc, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le
        (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => psi_zero_eq k) _)
    calc stepped_function_value η ψ s u * Real.exp (-u) ≤ stepped_function_value η ψ s u * Real.exp (-((s : ℝ) * η)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [(hsupp u hc).1])) (hnn u)
      _ = Real.exp (-((s : ℝ) * η)) * stepped_function_value η ψ s u := mul_comm _ _
      _ ≤ Real.exp (-((s : ℝ) * η)) * G u :=
          mul_le_mul_of_nonneg_left (hle u) (Real.exp_pos _).le

end spectral_character_approximation.bump_function_integral_bounds

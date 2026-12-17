module
public import Proofs.smoothed_kernel_sum
public import Proofs.bump_function_approximation
public import Proofs.clamped_ramp_bounds
public import Proofs.additive_combinatorics_sieve_15

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.weighted_average_threshold_bounds
open additive_combinatorics_sieve

theorem piecewise_on_A_equals_gamma {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) (μ : ℝ) :
    weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∈
      Set.Icc 0 1 := by
  unfold weighted_average_with_threshold
  split_ifs
  · exact smoothed_sum_in_unit_interval (property_of_composition (by norm_num) (by norm_num) hℓ) (by norm_num)
      (by norm_num) hh hh' j₁ j₂ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem pair_quantity_vanishes_far_apart {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hβ : 0 < β)
    {j₁ j₂ : ℤ} {μ : ℝ} (hμ : β * Real.exp (((j₂ : ℝ) + ceil_eta_over_h (1 / 20) h₀) * h₀) ≤ μ) :
    weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ = 0 := by
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  unfold weighted_average_with_threshold
  simp only [hμ0, ↓reduceIte]
  apply smoothed_sum_vanishes_far (property_of_composition (by norm_num) (by norm_num) hℓ) (by norm_num) (by norm_num) hh
  intro hmem
  have h1 : ((j₂ : ℝ) + ceil_eta_over_h (1 / 20) h₀) * h₀ ≤ Real.log (μ / β) := by
    rw [Real.le_log_iff_exp_le (div_pos hμ0 hβ), le_div_iff₀ hβ, mul_comm]
    exact hμ
  have h2 : (j₂ : ℝ) + ceil_eta_over_h (1 / 20) h₀ ≤ Real.log (μ / β) / h₀ := by
    rw [le_div_iff₀ hh]; exact h1
  have h3 : j₂ + (ceil_eta_over_h (1 / 20) h₀ : ℤ) ≤ ⌊Real.log (μ / β) / h₀⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact h2
  exact absurd hmem.2 (not_lt.mpr h3)

theorem integral_bounds_weighted_average_threshold_bounds {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀)
    (hh' : h₀ ≤ (1 / 20) ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) :
    0 ≤ ∫ μ, weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∧
      ∫ μ, weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ≤
        β * Real.exp (((j₂ : ℝ) + ceil_eta_over_h (1 / 20) h₀) * h₀) := by
  set t := β * Real.exp (((j₂ : ℝ) + ceil_eta_over_h (1 / 20) h₀) * h₀) with ht
  have height_of_finite_family_nonneg : 0 ≤ t := by positivity
  set φ := weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂
    with hφ
  have hmem := piecewise_on_A_equals_gamma (β := β) hℓ hh hh' j₁ j₂
  refine ⟨integral_nonneg fun μ => (hmem μ).1, ?_⟩
  have hle : ∀ μ, φ μ ≤ (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hμ]; exact (hmem μ).2
    · rw [Set.indicator_of_notMem hμ]
      rcases le_or_gt μ 0 with h0 | h0
      · simp only [φ, weighted_average_with_threshold, not_lt.mpr h0, ↓reduceIte, le_refl]
      · have : t ≤ μ := by
          by_contra hc
          exact hμ ⟨h0, (not_le.mp hc).le⟩
        exact (pair_quantity_vanishes_far_apart hℓ hh hβ this).le
  have hint : Integrable ((Set.Ioc 0 t).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  calc ∫ μ, φ μ ≤ ∫ μ, (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (hmem μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = t := by
        rw [integral_indicator_const _ measurableSet_Ioc]
        simp [height_of_finite_family_nonneg]

theorem measurable_weighted_average_threshold_bounds (ℓ h₀ β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20) h₀ β
      j₁ j₂) := by
  unfold weighted_average_with_threshold
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable
    (normalized_partial_sum (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20) h₀ j₁ j₂)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))

theorem nnreal_bound {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) :
    decreasing_truncated_sequence_prop 1 (zero_or_gamma_selector fun μ => (weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) ∧
      ∀ n μ, ((zero_or_gamma_selector (fun μ => (weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) n μ : ℝ≥0) : ℝ) ≤ 1 := by
  have hmem := piecewise_on_A_equals_gamma (β := β) hℓ hh hh' j₁ j₂
  refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro n
    simp only [zero_or_gamma_selector]
    split_ifs
    · exact (measurable_weighted_average_threshold_bounds ℓ h₀ β j₁ j₂).real_toNNReal
    · exact measurable_const
  · intro n μ
    simp only [zero_or_gamma_selector]
    split_ifs
    · exact Real.toNNReal_le_one.mpr (hmem μ).2
    · simp
  · intro n μ
    cases n <;> simp [zero_or_gamma_selector]
  · intro n hn
    simp [zero_or_gamma_selector, show n ≠ 0 by omega]
  · intro n μ
    cases n
    · simp only [zero_or_gamma_selector, ↓reduceIte, Real.coe_toNNReal', max_le_iff]
      exact ⟨(hmem μ).2, zero_le_one⟩
    · simp [zero_or_gamma_selector]

theorem diagonal_zero_2 (ℓ h₀ β : ℝ) (j : ℤ) (μ : ℝ) :
    weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20) h₀ β j j μ = 0 := by
  unfold weighted_average_with_threshold normalized_partial_sum
  simp

theorem diagonal_product_bound_instance (w : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {S : ℝ} (hS : 0 ≤ S) (h : ℕ) {q : ℕ} [NeZero q]
    (ℓ h₀ β : ℝ) (j : ℤ) {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun μ =>
      (orbit_set_def (2 ^ h) α (weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20)
        h₀ β j j μ)).toNNReal) (fun _ => q) B e := by
  have h_sum_elim_eq : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun μ =>
      (orbit_set_def (2 ^ h) α (weighted_average_with_threshold (fun x => (iterate_operator (200 * ℓ) (nonneg_bump_function (1 / 20)) x : ℝ)) (1 / 20)
        h₀ β j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [diagonal_zero_2, orbit_set_def, zero_or_gamma_selector, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [h_sum_elim_eq]
  intro X _
  exact (w.trivial_field_galois_approximation ω hS 1 _).mono hB he

theorem min_toNNReal_identity {h : ℕ} {φ : ℝ → ℝ} (h0 : ∀ μ, 0 ≤ φ μ) :
    (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) (n : ℕ) (μ : ℝ) =>
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * ((zero_or_gamma_selector (fun μ => (φ μ).toNNReal) n μ : ℝ≥0) : ℝ) / 1 - α))) =
      fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => zero_or_gamma_selector fun μ => (orbit_set_def (2 ^ h) α (φ μ)).toNNReal := by
  funext P α n μ
  have hα : (0 : ℝ) ≤ ((α : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases n with _ | n
  · simp only [zero_or_gamma_selector, ↓reduceIte]
    apply NNReal.coe_injective
    simp only [NNReal.coe_min, NNReal.coe_one, Real.coe_toNNReal', orbit_set_def, div_one, max_eq_left (h0 μ)]
    push_cast
    rw [max_eq_left (le_min zero_le_one (le_max_right _ _))]
  · simp only [zero_or_gamma_selector, Nat.succ_ne_zero, ↓reduceIte, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_div,
      zero_sub]
    rw [Real.toNNReal_of_nonpos (by linarith)]
    simp

end additive_combinatorics_sieve.weighted_average_threshold_bounds

module

public import Proofs.step_function_entropy
public import Proofs.step_function_copair_integral

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace step_function_is_staircase
variable {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {δ R R' : ℝ}

theorem exists_bounded (hy : step_function_is_staircase y δ R) : y.bounded_support_step R :=
  ⟨fun _ ha => top_le_iff.1 (hy.2.1 ▸ y.anti ha), hy.2.2⟩

theorem step_constant_implies_bounded (h : ∀ a, y.step a = y.step (δ * ⌈a / δ⌉)) (hR : y.bounded_support_step R) : step_function_is_staircase y δ R :=
  ⟨h, hR.low _ le_rfl, hR.high⟩

theorem delta_bounded_monotone (hy : step_function_is_staircase y δ R) (h : R ≤ R') : step_function_is_staircase y δ R' :=
  ⟨hy.1, hy.exists_bounded.low _ (neg_le_neg h), fun a ha => hy.2.2 a (h.trans_lt ha)⟩

theorem delta_bounded_round_down (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) : step_function_is_staircase y δ (⌊R / δ⌋₊ * δ) := by
  rcases le_or_gt 0 R with hR | hR
  · refine ⟨hy.1, ?_, fun a ha => ?_⟩
    · rw [← hy.2.1, hy.1 (-R), neg_div, Int.ceil_neg, ← Int.natCast_floor_eq_floor (div_nonneg hR hδ.le)]
      simp [mul_comm]
    · rw [hy.1 a]
      refine hy.2.2 _ ?_
      have h₁ : ((⌊R / δ⌋₊ : ℤ) : ℝ) < a / δ := by rwa [lt_div_iff₀ hδ]
      have h₂ : ((⌊R / δ⌋₊ : ℤ) : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast Int.lt_ceil.2 h₁
      have h₃ := Nat.lt_floor_add_one (R / δ)
      rw [gt_iff_lt, ← div_lt_iff₀' hδ]
      exact h₃.trans_le h₂
  · exact hy.delta_bounded_monotone (hR.le.trans (by positivity))

theorem delta_bounded_finite_range (hδ : 0 < δ) (hy : step_function_is_staircase y δ R) : (range y.step).Finite := by
  refine (((finite_Icc ⌈-R / δ⌉ ⌈R / δ⌉).image fun k : ℤ => y.step (δ * k)).insert ⊥ |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · simp [hy.exists_bounded.low a h₁]
  rcases le_or_gt a R with h₂ | h₂
  · refine .inr (.inr ⟨⌈a / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, (hy.1 a).symm⟩) <;> gcongr
  · simp [hy.2.2 a h₂]

theorem ball_map {L' : Type} [valued_complete_lattice L'] (f : L →o L') (boolean_component_weight) (ht) (hy : step_function_is_staircase y δ R) :
    step_function_is_staircase (step_function_structure_entropy_decomposition_determinant.ball_map f boolean_component_weight ht y) δ R := by
  refine ⟨fun a => congrArg f (hy.1 a), (congrArg f hy.2.1).trans ht, fun a ha => ?_⟩
  rw [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, hy.2.2 a ha]
  exact valued_complete_lattice.val_nonpos_implies_bot_valued_lattice_interval_properties_2 (by rw [boolean_component_weight, valued_complete_lattice.val_bot])
end step_function_is_staircase

namespace step_function_structure_entropy_decomposition_determinant
variable {L : Type} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {δ R : ℝ}

theorem shifted_path_delta_bounded (hδ : 0 < δ) (hR : y.bounded_support_step R) {θ : ℝ} (hθ : θ ∈ Ico 0 δ) :
    step_function_is_staircase ((y.is_unit_modulation δ θ hδ).is_unit_translation (-θ)) δ (R + 2 * δ) := by
  have step : ∀ a, ((y.is_unit_modulation δ θ hδ).is_unit_translation (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  refine .step_constant_implies_bounded (fun a => ?_) ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := Int.ceil_lt_add_one (a / δ)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
    exact (step a).trans (hR.low _ (by linarith [hθ.2]))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (step a).trans (hR.high _ (by linarith [hθ.1]))

theorem exists_shift_reduces_integral_orthogonal_pair_lattice_steps (hy : (range y.step).Finite) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (hχ : ∀ a, 0 ≤ χ (y.step a)) :
    ∃ θ ∈ Ico 0 δ, ∫ a, χ ((y.is_unit_modulation δ θ hδ).step a) ≤ ∫ a, χ (y.step a) := by
  obtain ⟨R, hR⟩ := exists_bounded_radius hy
  obtain ⟨r, hr⟩ := exists_nat_ge ((R + 2 * δ) / δ)
  rw [div_le_iff₀ hδ] at hr
  set g : ℝ → ℝ := fun u => χ (y.step (δ * u)) with hg
  have int : Integrable g := (step_function_integrable_orthogonal_pair_lattice_steps_2 hy χ h₀ h₁).comp_mul_left' hδ.ne'
  set G : ℝ → ℝ := fun u => ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, g (u + i) with hG
  have h_integrable_shift : ∀ i : ℤ, IntegrableOn (fun u => g (u + i)) (Ico 0 1) := fun i => (int.comp_add_right i).integrableOn
  have mean : ∫ u in Ico 0 1, G u ≤ ∫ u, g u := by
    rw [hG, integral_finsetSum _ fun i _ => h_integrable_shift i]
    simp only [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact sum_le_hasSum _ (fun i _ => intervalIntegral.integral_nonneg zero_le_one fun u _ => hχ _)
      int.hasSum_intervalIntegral_comp_add_int
  obtain ⟨u, hu, le⟩ := exists_le_setAverage (μ := volume) (s := Ico (0 : ℝ) 1) (f := G) (by simp) (by simp)
    (integrable_finsetSum _ fun i _ => h_integrable_shift i)
  have hθ : δ * u ∈ Ico 0 δ := ⟨mul_nonneg hδ.le hu.1, mul_lt_of_lt_one_right hδ hu.2⟩
  refine ⟨δ * u, hθ, ?_⟩
  have sum := (shifted_path_delta_bounded hδ hR hθ).integral_discretization hδ χ h₀ h₁ hr
  have rational_linear_map_integrality : δ * ∫ u, g u = ∫ a, χ (y.step a) := by
    rw [hg, Measure.integral_comp_mul_left (fun a => χ (y.step a)), abs_of_pos (inv_pos.2 hδ), smul_eq_mul,
      mul_inv_cancel_left₀ hδ.ne']
  simp only [shift_step_eq_translate] at sum
  rw [integral_sub_right_eq_self (fun a => χ ((y.is_unit_modulation δ (δ * u) hδ).step a))] at sum
  rw [setAverage_eq] at le
  rw [sum, ← rational_linear_map_integrality]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (le.trans (by simpa using mean))) hδ.le
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hg, hδ.ne', mul_add]
end step_function_structure_entropy_decomposition_determinant

namespace entropy_structure
variable {A : adelic_structure} (d : entropy_structure A) {y z : A.M.F} {δ R : ℝ}
include d

theorem subadditivity_integral_with_weights (hδ : 0 < δ) (hR : δ ≤ R) (successor_x : A.finite_step_range_condition y) (cubic_polynomial_log_height_main_inequality : A.finite_step_range_condition z) (hy : step_function_is_staircase y δ R)
    (hz : step_function_is_staircase z δ R) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) (w : Nat.Primes → ℝ) (c : ℝ)
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.sup_relation_real ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    (∫ a, χ (y.step a)) + (∫ a, χ (z.step a)) + ∑' ℓ, w ℓ * A.Sub_scaled ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      ∫ a, χ ((y ⊞₂ z).step a) := by
  have h := d.gray_code_list hδ hR successor_x cubic_polynomial_log_height_main_inequality hy hz χ h₀ w c hw e he hχ
  have hy' := hy.delta_bounded_round_down hδ
  have hz' := hz.delta_bounded_round_down hδ
  rw [hy'.integral_discretization hδ χ h₀ h₁ le_rfl, hz'.integral_discretization hδ χ h₀ h₁ le_rfl,
    (hy'.box hδ hz').integral_discretization hδ χ h₀ h₁ (r := 2 * ⌊R / δ⌋₊) (by push_cast; linarith), ← mul_add,
    ← Finset.sum_add_distrib]
  exact_mod_cast h

end entropy_structure
end entropy_decomposition_determinant

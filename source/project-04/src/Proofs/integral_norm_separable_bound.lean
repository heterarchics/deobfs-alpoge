import Proofs.algebraic_group_topology
import Proofs.representing_measure

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace topology_and_measure_on_omega

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

omit [TopologicalSpace X] in
private theorem integral_monotone_in_g {g h : X → ℝ≥0∞} (hle : ∀ x, g x ≤ h x) : U.top_val g ≤ U.top_val h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hle x

omit [TopologicalSpace X] in
private theorem integral_mul_const_2 {c : ℝ≥0∞} (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.top_val (fun x => c * g x) = c * U.top_val g := by
  simp only [structure_with_polynomial_data.top_val, ENNReal.tsum_mul_left]
  exact lintegral_const_mul' _ _ hc

private theorem norm_add_sq_le_two (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : ‖a + b‖₊ ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) :=
    (pow_le_pow_left₀ zero_le (nnnorm_add_le a b) 2).trans add_sq_le
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h

private theorem measurable_norm_sq_times_weight (sh : covering_basic_properties) (hU : U.valid_branch_chart) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) {f : X → ℂ} (hf : U.holomorphic_on_chart f) :
    Measurable (U.Ω.domRestrict fun x => ‖f x‖ₑ ^ 2 * w x) :=
  (((sh n X U hU).2.2.2.2.2.1 f hf).domRestrict.measurable.enorm.pow_const 2).mul hw.domRestrict.measurable

theorem span_eq_set_weight (sh : covering_basic_properties) (hU : U.valid_branch_chart) {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) :
    (Submodule.span ℂ (U.degree_submodule w) : Set (X → ℂ)) = U.degree_submodule w := by
  borelize ↥U.Ω
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨analytic_on_const 0, fun _ _ => rfl, by simp [structure_with_polynomial_data.top_val]⟩
  | add f g _ _ hf hg =>
    refine ⟨holomorphic_add hf.1 hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx], ?_⟩
    calc U.top_val (fun x => ‖(f + g) x‖ₑ ^ 2 * w x)
        ≤ U.top_val (fun x => 2 * (‖f x‖ₑ ^ 2 * w x + ‖g x‖ₑ ^ 2 * w x)) := integral_monotone_in_g fun x => by
          rw [← add_mul, ← mul_assoc]
          exact mul_le_mul_left (norm_add_sq_le_two _ _) _
      _ = 2 * (U.top_val (fun x => ‖f x‖ₑ ^ 2 * w x) + U.top_val fun x => ‖g x‖ₑ ^ 2 * w x) := by
          rw [integral_mul_const_2 ENNReal.ofNat_ne_top]
          simp only [structure_with_polynomial_data.top_val, ENNReal.tsum_add]
          rw [lintegral_add_left (measurable_countable_sum sh hU (measurable_norm_sq_times_weight sh hU hw hf.1))]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2 ⟨hf.2.2, hg.2.2⟩)
  | smul c f _ hf =>
    refine ⟨analytic_on_mul (analytic_on_const c) hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    have hc : ‖c‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
    simp only [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, mul_assoc]
    rw [integral_mul_const_2 hc]
    exact ENNReal.mul_lt_top hc.lt_top hf.2.2

theorem span_eq_set_real_weight (φ : X → ℝ) : (Submodule.span ℂ (U.cauchy_bounded_distance φ) : Set (X → ℂ)) = U.cauchy_bounded_distance φ := by
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨analytic_on_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨hf, rational_in_zmultiples_implies_zero, C, hC⟩ := hf
    obtain ⟨hg, hg0, D, hD⟩ := hg
    refine ⟨holomorphic_add hf hg, fun x hx => by simp [rational_in_zmultiples_implies_zero x hx, hg0 x hx], 2 * (C + D), fun x hx => ?_⟩
    calc ‖(f + g) x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := add_sq_le
      _ ≤ 2 * (C + D) * Real.exp (φ x) := by linarith [hC x hx, hD x hx]
  | smul c f _ hf =>
    obtain ⟨hf, rational_in_zmultiples_implies_zero, C, hC⟩ := hf
    refine ⟨analytic_on_mul (analytic_on_const c) hf, fun x hx => by simp [rational_in_zmultiples_implies_zero x hx], ‖c‖ ^ 2 * C, fun x hx => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

theorem integral_exp_decay_finite (sh : covering_basic_properties) (hU : U.valid_branch_chart) :
    U.top_val (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤ := by
  have hr : (Module.finrank ℝ (complex_vector_main_multivariable_approximation n) : ℝ) < 2 * (n + 1) := by
    have : Module.finrank ℝ (complex_vector_main_multivariable_approximation n) = n * 2 := by simp [Module.finrank_pi_fintype]
    rw [this]
    push_cast
    linarith
  have hint := (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (complex_vector_main_multivariable_approximation n))) hr).lintegral_lt_top
  refine lt_of_le_of_lt (integral_monotone_in_g fun x => ?_) ((integral_inequality_bound sh hU _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hint))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [structure_with_polynomial_data.α, ← neg_mul, mul_comm, ← Real.rpow_def_of_pos (one_plus_sum_sq_norms_pos _),
    show -(2 * (n + 1 : ℝ)) / 2 = -(n + 1) by ring]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 (by positivity))
  linarith [norm_sq_le_quadratic_form_cone_bound_implication_chain (U.p x)]

end topology_and_measure_on_omega

open topology_and_measure_on_omega in
theorem complex_polynomial_norm_separable_bound : covering_basic_implies_polynomial_norm_bound := by
  intro sh n X _ U hU
  refine ⟨⟨t2_space_omega hU, second_countable_omega sh hU, locally_compact_omega hU, ?_⟩,
    fun w hw => span_eq_set_weight sh hU hw, span_eq_set_real_weight, integral_exp_decay_finite sh hU⟩
  intro _ _
  obtain ⟨μ, hμ⟩ := existence_of_representing_measure sh hU
  exact ⟨μ, representing_measure_locally_finite sh hU hμ, integral_formula_implies_open_positive_measure sh hU hμ,
    fun g hg => ⟨measurable_countable_sum sh hU hg, hμ g hg⟩⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate

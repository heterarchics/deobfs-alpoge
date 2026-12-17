module

public import Proofs.step_convolution_properties
public import Proofs.metric_space_integral_dist

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
variable {L : Type*} [valued_complete_lattice L]

theorem identity_satisfies_ultrafilter_limit_structure_3 : chain_threshold_structure id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem clamp_lipschitz_one (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min (A : ℝ)).const_max (-(A : ℝ))

theorem clamp_is_l1_map (A : ℝ≥0) : chain_threshold_structure fun a => max (-A) (min A a) := by
  refine ⟨fun a b h => by gcongr, 1, fun a => ?_⟩
  have := (clamp_lipschitz_one A).dist_le_mul a 0
  simp [A.coe_nonneg] at this
  linarith

theorem clamp_residual_squared_identity (A : ℝ≥0) (a : ℝ) :
    (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have := A.coe_nonneg
  grind [abs_of_nonneg, abs_of_nonpos]

theorem quantization_residual_in_interval {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h1 := (le_div_iff₀ hδ).1 (Int.floor_le ((a - θ) / δ))
  have h2 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem quantization_is_l1_map {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : chain_threshold_structure fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have := Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h θ) hδ.le)
    gcongr
  · have h := quantization_residual_in_interval hδ θ a
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2, le_abs_self a, neg_abs_le a, abs_nonneg a]

theorem dist_squared_as_integral_inner_product_integral_identities (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.measure_m_equals_opaque_constant := by
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
  have hd : Measurable fun a : ℝ => (a, a) := measurable_id.prodMk measurable_id
  rw [integral_distance_squared_formula, joint_measure_map_under_composition, joint_measure_diagonal, Measure.map_map hm hd,
    integral_map (hm.comp hd).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  rfl

theorem dist_to_comp_squared_integral {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.measure_m_equals_opaque_constant := by
  simpa [comp_identity] using dist_squared_as_integral_inner_product_integral_identities id φ identity_satisfies_ultrafilter_limit_structure_3 h x

theorem lipschitz_composition_preserves_lipschitz {φ : ℝ → ℝ} (h : chain_threshold_structure φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) := by
  refine .of_dist_le_mul fun x y => le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, φ p.2) :=
    (h.mono.measurable.comp measurable_fst).prodMk (h.mono.measurable.comp measurable_snd)
  rw [integral_distance_squared_formula, joint_measure_map_under_composition, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), mul_pow, integral_distance_squared_formula, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _)
    (((fst_memLp_two_product_measure x y).sub (snd_memLp_two_product_measure x y)).integrable_sq.const_mul _) (ae_of_all _ fun p => ?_)
  simpa [Real.dist_eq, mul_pow] using pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2

theorem clamp_operator_lipschitz (A : ℝ≥0) : LipschitzWith 1 (is_rat_trunc A : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) := by
  rw [show (is_rat_trunc A : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) = comp _ (clamp_is_l1_map A) from funext (comp_clamp_eq A _)]
  exact lipschitz_composition_preserves_lipschitz _ (clamp_lipschitz_one A)

theorem soft_threshold_distance_squared (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist x (x.is_rat_trunc A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.measure_m_equals_opaque_constant := by
  rw [comp_clamp_eq A (clamp_is_l1_map A) x, dist_to_comp_squared_integral]
  exact integral_congr_ae (ae_of_all _ fun a => clamp_residual_squared_identity A a)

theorem l2_norm_bound_by_sup {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) :
    d ≤ δ * √(μ.real univ) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) (integrable_const _)
    (hf.mono fun p hp => ?_)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2

theorem approx_point_within_delta {δ θ : ℝ} (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist x (x.quantize_step δ θ hδ) ≤ δ * √(lift_sum_formula L) := by
  rw [step_one_eq_floor_comp hδ (quantization_is_l1_map hδ θ), ← marginal_total_mass x]
  exact l2_norm_bound_by_sup hδ.le (dist_to_comp_squared_integral _ x) (ae_of_all _ fun a =>
    abs_le.2 ⟨by linarith [(quantization_residual_in_interval hδ θ a).1], (quantization_residual_in_interval hδ θ a).2⟩)

theorem mutual_approx_bound {x y : step_function_structure_entropy_decomposition_determinant L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.translate_step δ)
    (h₂ : y ≤ x.translate_step δ) : dist x y ≤ δ * √(lift_sum_formula L) := by
  have h : ∀ᵐ p ∂joint_step_measure x y, p.2 ≤ p.1 + δ :=
    ae_of_ae_map measurable_swap.aemeasurable (joint_measure_swap x y ▸ almost_everywhere_bound_from_le_shift h₂)
  rw [← product_measure_real_univ_eq_base x y]
  exact l2_norm_bound_by_sup hδ (integral_distance_squared_formula x y) (((almost_everywhere_bound_from_le_shift h₁).and h).mono fun p hp =>
    abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩)

theorem scale_tendsto_identity (x : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun A : ℝ≥0 => is_rat_trunc A x) atTop (𝓝 x) := by
  have hsq : Tendsto (fun A : ℝ≥0 => ∫ a, max (|a| - A) 0 ^ 2 ∂x.measure_m_equals_opaque_constant) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := x.measure_m_equals_opaque_constant) (l := atTop)
      (F := fun (A : ℝ≥0) (a : ℝ) => max (|a| - A) 0 ^ 2) (f := fun _ => (0 : ℝ))
      (fun a : ℝ => a ^ 2) (.of_forall fun A => (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun A => ae_of_all _ fun a => ?_) (identity_memLp_two x).integrable_sq
      (ae_of_all _ fun a => ?_)
    · simpa only [integral_zero] using this
    · rw [Real.norm_of_nonneg (by positivity), ← sq_abs a]
      gcongr
      exact max_le (by linarith [A.coe_nonneg]) (abs_nonneg a)
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop |a|.toNNReal).mono fun A hA => ?_)
      simp [Real.toNNReal_le_iff_le_coe.1 hA]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm x, ← soft_threshold_distance_squared, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
end entropy_decomposition_determinant

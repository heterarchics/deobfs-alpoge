module

public import Proofs.convolution_step_bounds
public import Proofs.metric_space_step_function

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
variable {L : Type*} [valued_complete_lattice L]

theorem identity_satisfies_property_ultrafilter_limit_structure_3 : chain_threshold_structure id := ⟨monotone_id, 1, fun a => by simp⟩

theorem clamp_function_measurable (A : ℝ≥0) : chain_threshold_structure fun a => max (-A) (min A a) := by
  refine ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => ?_⟩
  have hA : (0 : ℝ) ≤ A := A.2
  have bound : |max (-(A : ℝ)) (min A a)| ≤ A :=
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  nlinarith [abs_nonneg a]

theorem clamp_function_lipschitz (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min _).const_max _

theorem clamp_residual_identity (A : ℝ≥0) (a : ℝ) : (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have hA : (0 : ℝ) ≤ A := A.2
  rcases le_total a (-A) with h₁ | h₁
  · rw [min_eq_right (by linarith), max_eq_left h₁, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  rcases le_total a A with h₂ | h₂
  · rw [min_eq_right h₂, max_eq_right h₁, max_eq_right (sub_nonpos.2 (abs_le.2 ⟨h₁, h₂⟩)), sub_self]
  · rw [min_eq_left h₂, max_eq_right (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith)]

theorem floor_shift_in_interval {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h₁ := (le_div_iff₀' hδ).1 (Int.floor_le ((a - θ) / δ))
  have h₂ := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem floor_step_function_measurable {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : chain_threshold_structure fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have : ⌊(a - θ) / δ⌋ ≤ ⌊(b - θ) / δ⌋ := Int.floor_mono (by gcongr)
    gcongr
  · obtain ⟨h₁, h₂⟩ := floor_shift_in_interval hδ θ a
    have h₃ := mul_nonneg hδ.le (abs_nonneg a)
    exact abs_le.2 ⟨by linarith [neg_abs_le a], by linarith [le_abs_self a]⟩

theorem dist_comp_sq_integral (φ ψ : ℝ → ℝ) (hφ : chain_threshold_structure φ) (hψ : chain_threshold_structure ψ) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.ad_equiv_t_scalar_action := by
  have m₁ := hφ.mono.measurable
  have m₂ := hψ.mono.measurable
  rw [rep_distance_squared, pair_map_composition, pair_diagonal, Measure.map_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem dist_sq_as_integral_of_residual_sq {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.ad_equiv_t_scalar_action := by
  simpa only [comp_id_eq_self_orthogonal_pair_lattice_steps, id_eq] using dist_comp_sq_integral id φ identity_satisfies_property_ultrafilter_limit_structure_3 h x

theorem comp_lipschitz {φ : ℝ → ℝ} (h : chain_threshold_structure φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) := by
  have m := h.mono.measurable
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, rep_distance_squared, rep_distance_squared, pair_map_composition, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _)
    (((fst_memLp2_coupling x y).sub (snd_memLp2_coupling x y)).integrable_sq.const_mul _) (.of_forall fun p => ?_)
  have := pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2
  rwa [mul_pow, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at this

theorem clamp_operator_lipschitz (A : ℝ≥0) : LipschitzWith 1 (is_unit_dilation A : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) := by
  rw [show (is_unit_dilation A : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) = comp _ (clamp_function_measurable A) from funext (clamp_eq_comp A _)]
  exact comp_lipschitz _ (clamp_function_lipschitz A)

theorem clamp_operator_dist_sq (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : dist x (x.is_unit_dilation A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.ad_equiv_t_scalar_action := by
  rw [clamp_eq_comp A (clamp_function_measurable A), dist_sq_as_integral_of_residual_sq]
  simp only [clamp_residual_identity]

theorem l2_bound_by_sup_times_measure {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) : d ≤ δ * √(μ.real univ) := by
  refine le_of_sq_le_sq (h := ?_) (by positivity)
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (integrable_const _) ?_
  filter_upwards [hf] with p hp using sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2

theorem floor_shift_dist_bound {δ θ : ℝ} (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) : dist x (x.is_unit_modulation δ θ hδ) ≤ δ * √(top_val L) := by
  rw [quantize_eq_comp hδ (floor_step_function_measurable hδ θ), ← real_univ_eq_total x]
  refine l2_bound_by_sup_times_measure hδ.le (dist_sq_as_integral_of_residual_sq _ x) (.of_forall fun a => ?_)
  obtain ⟨h₁, h₂⟩ := floor_shift_in_interval hδ θ a
  rwa [abs_of_nonneg h₁]

theorem dist_bound_via_shift {x y : step_function_structure_entropy_decomposition_determinant L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.is_unit_translation δ) (h₂ : y ≤ x.is_unit_translation δ) :
    dist x y ≤ δ * √(top_val L) := by
  have up := pair_ae_le_add_delta h₁
  have down := pair_ae_le_add_delta h₂
  rw [pair_measure_swap x y] at down
  rw [← coupling_real_univ_eq_total x y]
  refine l2_bound_by_sup_times_measure hδ (rep_distance_squared x y) ?_
  filter_upwards [up, ae_of_ae_map measurable_swap.aemeasurable down] with p hp hq
  rw [Prod.fst_swap, Prod.snd_swap] at hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem truncation_tendsto_self (x : step_function_structure_entropy_decomposition_determinant L) : Tendsto (fun A : ℝ≥0 => is_unit_dilation A x) atTop (𝓝 x) := by
  have lim : Tendsto (fun A : ℝ≥0 => ∫ a, (max (|a| - A) 0) ^ 2 ∂x.ad_equiv_t_scalar_action) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.ad_equiv_t_scalar_action)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => a ^ 2) (.of_forall fun A => by fun_prop)
      (.of_forall fun A => .of_forall fun a => ?_) (identity_memLp2 x).integrable_sq (.of_forall fun a => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ A.2) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖a‖₊] with A hA
      rw [max_eq_right (sub_nonpos.2 (show |a| ≤ A from hA)), zero_pow two_ne_zero]
  simp only [← clamp_operator_dist_sq, integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero, dist_comm] using lim.sqrt

end step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities
end entropy_decomposition_determinant

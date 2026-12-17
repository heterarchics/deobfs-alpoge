module

public import Proofs.submodule_filtration_measure
public import Proofs.weighted_sum_integral_bounds
import Proofs.step_function_infimum

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.step_oscillation_discrepancy
open normed_smul_metric_space matrix_rank_step_function finite_strict_complete_distance
universe u

section relation_path_of_length
variable {L : Type*} [valued_complete_lattice L] {Z y : step_function_structure_entropy_decomposition_determinant L} {ξ : ℝ}

theorem step_shift_upper (hy : y.bounded_support_step ξ) (b : ℝ) : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem step_shift_lower (hy : y.bounded_support_step ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  refine step_function_structure_entropy_decomposition_determinant.inf_step_le_z_step (z := Z.is_unit_translation ξ) (fun a c => ?_) b
  rcases le_or_gt c ξ with h | h
  · exact inf_le_left.trans (Z.anti (by linarith))
  · rw [hy.high c h, inf_bot_eq]
    exact bot_le

def lift_to_QD (z : step_function_structure_entropy_decomposition_determinant L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem step_oscillation_nonneg (z : step_function_structure_entropy_decomposition_determinant L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ lift_to_QD z g r :=
  sub_nonneg.2 (step_function_structure_entropy_decomposition_determinant.val_monotone_modular_lattice_metric_2 (z.anti (by linarith)))

theorem step_oscillation_tendsto_zero {z : step_function_structure_entropy_decomposition_determinant L} {g : ℝ} (nonarchimedean_valuation_sum_bound : z.ad_equiv_t_scalar_action {g} = 0) : Tendsto (lift_to_QD z g) (𝓝 0) (𝓝 0) := by
  have cont := (z.continuous_at_step_when_no_atom nonarchimedean_valuation_sum_bound).tendsto
  have low : Tendsto (fun r : ℝ => g - r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (sub_zero g)
  have high : Tendsto (fun r : ℝ => g + r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (add_zero g)
  have lim := (cont.comp low).sub (cont.comp high)
  rwa [sub_self] at lim
end relation_path_of_length

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.filtration_x) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).bounded_support_step ξ)
  {ϱ : ℝ≥0} (h_kernel_cond : ϱ ≠ 0)
include hg hy h_kernel_cond

omit [Fintype κ] in
theorem step_uniform_bound_outside_interval {b : ℝ} (j : Fin (C.n + 1)) (tail_span : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have cut : z.step (g j) = (ϱ • z).step (ϱ * g j) := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div h_kernel_cond, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h_kernel_cond)]
  rcases hg j with e | e | e <;> rw [e]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  rw [cut]
  rcases le_or_gt b (ϱ * g j - ξ) with h | h
  · exact .inl fun i => ((ϱ • z).anti (by linarith)).trans (step_shift_upper (hy i) b)
  · have h' : ϱ * g j + ξ ≤ b := not_lt.1 fun l => tail_span ⟨h, l⟩
    exact .inr fun i => (step_shift_lower (hy i) b).trans ((ϱ • z).anti (by linarith))

theorem convolution_step_discrepancy_bound (ratio_le_sum_cross : has_standard_column_property v) (hξ : 0 ≤ ξ) (b : ℝ) :
    r_log_bound (weighted_sup_of_submodules v fun i => (ϱ • z ⊞₂ y i).step b) - r_log_bound (weighted_sup_of_submodules v fun i => C.filtration_order_embedding Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * lift_to_QD z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := NNReal.coe_pos.2 h_kernel_cond.bot_lt
  have nonneg : ∀ j, 0 ≤ (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      (fun _ => Fintype.card κ * lift_to_QD z (g j) (2 * ξ / ϱ)) b := fun j =>
    indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (step_oscillation_nonneg z _ (by positivity))) b
  by_cases of_target : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := of_target
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    refine measure_difference_bound_step_oscillation_discrepancy ratio_le_sum_cross C (fun i => le_trans ?_ (step_shift_upper (hy i) b))
      (fun i => (step_shift_lower (hy i) b).trans ?_) fun k => ?_
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div h_kernel_cond]
      refine z.anti ?_
      rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
    · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div h_kernel_cond]
      refine z.anti ?_
      rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rcases hg k with e | e | e <;> rw [e]
      exacts [.inr le_top, .inl bot_le, (le_total _ _).imp (z.anti ·) (z.anti ·)]
  · rw [measure_invariant_under_complement ratio_le_sum_cross C fun j => step_uniform_bound_outside_interval C hg hy h_kernel_cond j fun hj => of_target ⟨j, hj⟩, sub_self]
    exact Finset.sum_nonneg fun j _ => nonneg j

theorem discrepancy_sum_bound (hm : M.top_val = 1) (ratio_le_sum_cross : has_standard_column_property v) (hξ : 0 ≤ ξ) :
    integrated_counting_function v (fun i => ϱ • z ⊞₂ y i) 0 - integrated_counting_function v (fun i => C.step_chart_map (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * lift_to_QD z (g j) (2 * ξ / ϱ)) := by
  have int := integrable_weighted_sum hm ratio_le_sum_cross (fun i => ϱ • z ⊞₂ y i) 0
  have pair_snd_has_int_bound := integrable_weighted_sum (C.map_gen_x.top_val.trans hm) ratio_le_sum_cross (fun i => C.step_chart_map (ϱ • z ⊞₂ y i)) 0
  have bump_function : ∀ j, Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => Fintype.card κ * lift_to_QD z (g j) (2 * ξ / ϱ)) := fun j =>
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [integrated_counting_function, integrated_counting_function, ← integral_sub int pair_snd_has_int_bound]
  refine le_of_le_of_eq (integral_mono (int.sub pair_snd_has_int_bound) (integrable_finsetSum Finset.univ fun j _ => bump_function j)
    fun b => ?_) ?_
  · refine (sub_sub_sub_cancel_right _ _ _).trans_le ?_
    simp only [Pi.zero_apply, sub_zero]
    exact convolution_step_discrepancy_bound C hg hy h_kernel_cond ratio_le_sum_cross hξ b
  · rw [integral_finsetSum _ fun j _ => bump_function j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring

omit hg hy h_kernel_cond [Fintype ρ] [DecidableEq ρ] in
theorem oscillation_sum_tendsto_zero (nonarchimedean_valuation_sum_bound : ∀ a, z.ad_equiv_t_scalar_action {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * lift_to_QD z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have radius : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / ϱ) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).const_div_atTop _
  simpa using tendsto_finsetSum Finset.univ fun j _ =>
    (((step_oscillation_tendsto_zero (nonarchimedean_valuation_sum_bound (g j))).comp radius).const_mul (Fintype.card κ : ℝ)).const_mul (2 * ξ)

end entropy_decomposition_determinant.step_oscillation_discrepancy

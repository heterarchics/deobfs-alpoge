module
public import Proofs.convex_measure_submodule
public import Proofs.integrated_counting_convexity
import Proofs.step_function_convolution_3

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
  have h := step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem step_shift_inequality (hy : y.bounded_support_step ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  rw [Z.left (b - ξ), step_function_structure_entropy_decomposition_determinant.add_step_in_D]
  refine le_iInf₂ fun c hc => iInf₂_le_of_le (c + ξ) (mem_Iio.2 (by linarith [mem_Iio.1 hc])) (iSup_le fun a => ?_)
  rcases le_or_gt c a with h | h
  · exact inf_le_left.trans (Z.anti h)
  · rw [hy.high _ (by linarith), inf_bot_eq]
    exact bot_le

private theorem step_scaled_lower_bound {ϱ : ℝ≥0} (h_kernel_cond : ϱ ≠ 0) (hy : y.bounded_support_step ξ) (b : ℝ) :
    Z.step ((b + ξ) / ϱ) ≤ (ϱ • Z ⊞₂ y).step b :=
  step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_kernel_cond Z _ ▸ step_shift_upper hy b

private theorem step_scaled_upper_bound {ϱ : ℝ≥0} (h_kernel_cond : ϱ ≠ 0) (hy : y.bounded_support_step ξ) (b : ℝ) :
    (ϱ • Z ⊞₂ y).step b ≤ Z.step ((b - ξ) / ϱ) :=
  step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_kernel_cond Z _ ▸ step_shift_inequality hy b

def lift_to_QD (z : step_function_structure_entropy_decomposition_determinant L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem pi_nonneg_x (z : step_function_structure_entropy_decomposition_determinant L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ lift_to_QD z g r :=
  sub_nonneg.2 (step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (z.anti (by linarith)))

theorem tendsto_zero_at_zero {z : step_function_structure_entropy_decomposition_determinant L} {g : ℝ} (le_add_dup : z.measure_m_equals_opaque_constant {g} = 0) : Tendsto (lift_to_QD z g) (𝓝 0) (𝓝 0) := by
  have c := (step_function_structure_entropy_decomposition_determinant.step_continuous_at_nonjump z le_add_dup).tendsto
  have h := (c.comp ((continuous_sub_left g).tendsto' 0 g (sub_zero g))).sub
    (c.comp ((by fun_prop : Continuous (g + ·)).tendsto' 0 g (add_zero g)))
  rwa [sub_self] at h
end relation_path_of_length

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.filtration_x) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).bounded_support_step ξ)
  {ϱ : ℝ≥0} (h_kernel_cond : ϱ ≠ 0)
include hg hy h_kernel_cond

omit [Fintype κ] in
theorem step_separation_outside_interval {b : ℝ} (j : Fin (C.n + 1)) (tail_span : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have pos : (0 : ℝ) < ϱ := by positivity
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at tail_span
  rcases hg j with h | h | h <;> rw [h]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  · refine tail_span.imp (fun l i => (z.anti ?_).trans (step_scaled_lower_bound h_kernel_cond (hy i) b)) fun l i => (step_scaled_upper_bound h_kernel_cond (hy i) b).trans (z.anti ?_)
    · exact (div_le_iff₀ pos).2 (by linarith)
    · exact (le_div_iff₀ pos).2 (by linarith)

theorem step_discrepancy_bound (boolean_component_weight : has_standard_column_property v) (hξ : 0 ≤ ξ) (b : ℝ) :
    theta_log_map (weighted_sup_of_submodules v fun i => (ϱ • z ⊞₂ y i).step b) - theta_log_map (weighted_sup_of_submodules v fun i => C.chain_order_hom Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * lift_to_QD z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := by positivity
  have term (j) : 0 ≤ (Fintype.card κ : ℝ) * lift_to_QD z (g j) (2 * ξ / ϱ) :=
    mul_nonneg (Nat.cast_nonneg _) (pi_nonneg_x z _ (by positivity))
  by_cases Z_satisfies_relation : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := Z_satisfies_relation
    have cmp (k) : C.c k ≤ z.step ((b + ξ) / ϱ) ∨ z.step ((b + ξ) / ϱ) ≤ C.c k := by
      rcases hg k with h | h | h <;> rw [h]
      exacts [.inr le_top, .inl bot_le, (le_total _ (g k)).imp (z.anti ·) (z.anti ·)]
    refine (convex_measure_product_gap_bound boolean_component_weight C (fun i => step_scaled_lower_bound h_kernel_cond (hy i) b) (fun i => step_scaled_upper_bound h_kernel_cond (hy i) b) cmp).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => indicator_nonneg (fun _ _ => term k) b) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    gcongr
    refine sub_le_sub (step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (z.anti ?_)) (step_function_structure_entropy_decomposition_determinant.val_monotone_orthogonal_pair_lattice_steps_3 (z.anti ?_))
    · rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
  · push Not at Z_satisfies_relation
    rw [convex_measure_product_invariance boolean_component_weight C fun k => step_separation_outside_interval C hg hy h_kernel_cond k (Z_satisfies_relation k), sub_self]
    exact Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => term k) b

theorem aggregation_discrepancy_bound (hm : M.lift_sum_formula = 1) (boolean_component_weight : has_standard_column_property v) (hξ : 0 ≤ ξ) :
    integrated_counting_function v (fun i => ϱ • z ⊞₂ y i) 0 - integrated_counting_function v (fun i => C.chain_module_map (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * lift_to_QD z (g j) (2 * ξ / ϱ)) := by
  have hm' : C.to_onnf_abbrev.lift_sum_formula = 1 := by
    rw [← hm]
    show theta_log_map (⊤ : C.to_onnf_abbrev.Sub Unit) = theta_log_map (⊤ : M.Sub Unit)
    rw [← (C.exists_order_hom_chain Unit).choose_spec.2.1]
    exact (C.exists_order_hom_chain Unit).choose_spec.1 ⊤
  have I₁ := integrable_of hm boolean_component_weight (fun i => ϱ • z ⊞₂ y i) 0
  have I₂ := integrable_of hm' boolean_component_weight (fun i => C.chain_module_map (ϱ • z ⊞₂ y i)) 0
  have I₃ (j) : Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => (Fintype.card κ : ℝ) * lift_to_QD z (g j) (2 * ξ / ϱ)) :=
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [integrated_counting_function, integrated_counting_function, ← integral_sub I₁ I₂]
  refine (integral_mono (I₁.sub I₂) (integrable_finsetSum .univ fun j _ => I₃ j) fun b => ?_).trans_eq ?_
  · have := step_discrepancy_bound C hg hy h_kernel_cond boolean_component_weight hξ b
    simp only [counting_function_with_offset, Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]
    exact this
  rw [integral_finsetSum _ fun j _ => I₃ j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  ring

omit hg hy h_kernel_cond [Fintype ρ] [DecidableEq ρ] in
theorem tendsto_sum_fintype_card_weighted_to_zero (le_add_dup : ∀ a, z.measure_m_equals_opaque_constant {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * lift_to_QD z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have r : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / (ϱ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  simpa using tendsto_finsetSum _ fun j _ => (((tendsto_zero_at_zero (le_add_dup (g j))).comp r).const_mul _).const_mul _

end entropy_decomposition_determinant.step_oscillation_discrepancy

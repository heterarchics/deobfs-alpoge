module
public import Proofs.padic_approximation_step

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_step_and_fiber_data
open normed_smul_metric_space matrix_step_filtration_foundations

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] {α : Type*} {l : Filter α}

theorem nnreal_smul_cancel {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (c⁻¹ • ·) h

theorem tendsto_nnreal_smul {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  have hc' := NNReal.tendsto_coe.2 hc
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => (dist_triangle _ (c i • x') _).trans_eq
    (by rw [dist_smul_eq_mul_dist_v2, dist_smul_eq])) ?_
  simpa using (hc'.mul hx).add ((hc'.sub_const (c' : ℝ)).abs.mul_const (dist x' 0))

theorem op_box_continuous [katet_metric_space X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  exact tendsto_nnreal_smul tendsto_const_nhds
    (katet_metric_space.geodesic_continuous_in_all_args hx hy tendsto_const_nhds (fun _ => h) h)
end Cone

theorem floor_div_p_pow_tendsto (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.2).comp (nnreal_pow_tendsto_atTop p)

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem shift_preserves_scale_bound {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.chain_transfer_class M M') {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) :
    is_step_function_matrix_step_filtration_foundations (d.to_module_map z) R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [finite_strict_complete_distance.chain_transfer_class.step_eval_eq]
  · exact congrArg _ (h1 a)
  · rw [h2, d.quotient_top_decomposition]
  · rw [h3, d.determinant_bot_eq_bot]

end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_step_and_fiber_data

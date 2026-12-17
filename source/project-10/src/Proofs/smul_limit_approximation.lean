module

public import Proofs.approximation_step_convergence

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_step_and_fiber_data
open normed_smul_metric_space matrix_step_filtration_foundations

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] {α : Type*} {l : Filter α}

theorem smul_left_cancel_nnreal {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  rw [← inv_smul_smul₀ hc x, h, inv_smul_smul₀ hc]

theorem tendsto_smul_nnreal {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) :=
  (normed_smul_metric_space.continuous_nnreal_smul.tendsto (c', x')).comp (hc.prodMk_nhds hx)

theorem box2_op_continuous [katet_metric_space X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) :=
  (infop_continuous.tendsto (x', y')).comp (f := fun i => (x i, y i)) (hx.prodMk_nhds hy)
end Cone

theorem floor_powers_approximate (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.coe_nonneg).comp (real_pow_tendsto_atTop p)

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem divisibility_preserved_under_map {M' : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M M') {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) :
    is_step_function_matrix_step_filtration_foundations (d.to_module_map z) R :=
  ⟨fun a => congrArg (d.full_step_window_sub Unit) (h.1 a), (congrArg (d.full_step_window_sub Unit) h.2.1).trans (d.map_top_is_top Unit),
    (congrArg (d.full_step_window_sub Unit) h.2.2).trans (step_function_structure_entropy_decomposition_determinant.map_bot_is_bot_orthogonal_pair_lattice_steps _ (d.length_preserved_by_graded Unit))⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.approximation_step_and_fiber_data

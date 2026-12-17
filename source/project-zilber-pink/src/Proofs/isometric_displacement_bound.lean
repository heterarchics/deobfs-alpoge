module

public import Proofs.action_distance_bounds
public import Proofs.equidistribution_mean_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open normed_smul_metric_space

theorem isometric_smul_dist_triangle {X : Type} [MetricSpace X] [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] (g : equiv_relabeling_as_monodromy_matrix)
    (x y : X) : dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : admissible_structure_entropy_decomposition_determinant K} {ι Δ : Type} [Fintype ι]

def displacement_bound_condition (L : term_znkbkc W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : saturation_set → Δ) (z : ι → W.M.F)
    (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : saturation_set → Γ) (x witt_index_inr_inr_inr_inl : ι → W.M.F) (x₀ : W.M.F) (χ : step_function_structure_entropy_decomposition_determinant L.S) (g : equiv_relabeling_as_monodromy_matrix)
    (δ : ℝ), proper_analytic_action_data E → Indep E Z →
    (∀ i, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_coloring E (x i) ∧ step_function_threshold_probabilistic_independence_bounds (witt_index_inr_inr_inr_inl i) R ∧ dist (witt_index_inr_inr_inr_inl i) (x i) ≤ τ) → is_nonpositive_on_special_set x₀ →
    stabilizer_of_coloring E x₀ → step_function_threshold_probabilistic_independence_bounds χ R → L.integrated_degree χ ≠ ∞ → ϑ * (L.integrated_degree χ).toReal ≤ 1 →
    (∀ i, dist (L.eval_at_point_integrated_degree_energy (ν i) χ) (x i) ≤ 3) → dist (L.eval_at_point_integrated_degree_energy 0 χ) x₀ ≤ 3 →
    (∀ i, dist (g • (witt_index_inr_inr_inr_inl i ⊞₂ z i)) (witt_index_inr_inr_inr_inl i ⊞₂ z i) ≤ δ) → dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

theorem eventually_positive_parameters :
    ∀ᶠ s : Sc in good_filter, 0 < s.sc_inv_lam_pow_c 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.sc_inv_lam_pow_c 16 := by
  filter_upwards [eventually_c_le_lam 1, lam_pow_a_le_j_eventually 4 21] with s hl left_kernel_of_one_minus_eps
  refine ⟨by unfold Sc.sc_inv_lam_pow_c; positivity, by linarith, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.sc_inv_lam_pow_c 16 := by rw [Sc.sc_inv_lam_pow_c, inv_pow]; field_simp; ring

theorem eventually_main_estimate : ∀ᶠ s : Sc in good_filter, ∀ {K : Type} [Field K] [Infinite K] (W : admissible_structure_entropy_decomposition_determinant K)
    [W.IsDense] (L : term_znkbkc W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ)
    (Z : saturation_set → Δ) (z : ι → W.M.F) (poly_family : step_function_structure_entropy_decomposition_determinant L.S), ultraproduct_transfer_framework ν s.J⁻¹ →
    (∀ i, stabilizer_of_coloring Z (z i) ∧ step_function_threshold_probabilistic_independence_bounds (z i) (s.lam ^ 5) ∧ p_adic_norm_formula (z i) ≤ m) →
    L.quadratic_energy_minimizer ν (s.sc_inv_lam_pow_c 16) z poly_family → step_function_threshold_probabilistic_independence_bounds poly_family (s.lam ^ 5) →
    displacement_bound_condition L ν (s.sc_inv_lam_pow_c 16) (s.lam ^ 5) (s.sc_inv_lam_pow_c 17) (20 * √(m + 1)) Z z (L.eval_at_point_integrated_degree_energy 0 poly_family) := by
  filter_upwards [_root_.entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.split 16, eventually_positive_parameters, eventually_c_le_lam 1] with s sp ⟨pos, h_last_bound_4, conditional_weight⟩ hl
    K _ _ W _ L ι Δ _ _ ν m Z z poly_family hν hz h₀ r₀
  intro Γ _ E x witt_index_inr_inr_inr_inl x₀ χ g δ hE hi hx n₀ f₀ hχ fin h_lattice_bound_4 Z_satisfies_relation le_distance_bound_with_threshold hg
  have hm : 0 ≤ m := (norm_nonneg_normed_cone_structure_3 _).trans (hz (Classical.arbitrary ι)).2.2
  have scaled_ker_projection : ∀ i, step_function_threshold_probabilistic_independence_bounds (witt_index_inr_inr_inr_inl i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => by
    simpa [two_mul] using (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, hξ, h_lift_sequence⟩ := L.chain_has_minimum hν pos (by positivity) conditional_weight _ scaled_ker_projection
  have sq := sp W L ν (s.sc_inv_lam_pow_c 16) (s.lam ^ 5) m E Z x witt_index_inr_inr_inr_inl z x₀ 0 χ poly_family ξ hν le_rfl
    (pow_le_pow_right₀ hl (by norm_num)) hm hE hi hx n₀ f₀ hz hχ fin h_lattice_bound_4 Z_satisfies_relation le_distance_bound_with_threshold h₀ r₀ hξ h_lift_sequence
  have lift_lower_bound_lift_bound_transfer := (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (sq.trans
    (by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num : _ ≤ (10 * √(m + 1)) ^ 2))
  have move := dist_bound_under_action L pos.le g hξ hξ hg ⟨_, _, hν, pos, by positivity, conditional_weight, scaled_ker_projection⟩ 0
  linarith [isometric_smul_dist_triangle g (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy 0 poly_family) (L.eval_at_point_integrated_degree_energy 0 ξ), dist_comm (L.eval_at_point_integrated_degree_energy 0 ξ) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy 0 poly_family)]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms

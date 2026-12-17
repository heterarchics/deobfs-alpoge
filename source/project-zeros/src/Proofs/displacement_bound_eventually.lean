module

public import Proofs.action_distance_split
public import Proofs.equidistribution_mean_bound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step
open normed_smul_metric_space

theorem isometric_smul_dist_triangle {X : Type} [MetricSpace X] [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] (g : equiv_relabeling_as_monodromy_matrix)
    (x y : X) : dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : admissible_structure_entropy_decomposition_determinant K} {ι Δ : Type} [Fintype ι]

def tensor_rank_existence (L : term_znkbkc W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : product_finite_type → Δ) (z : ι → W.M.F)
    (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : product_finite_type → Γ) (x witt_index_inr_inr_inr_inl : ι → W.M.F) (x₀ : W.M.F) (χ : step_function_structure_entropy_decomposition_determinant L.S) (g : equiv_relabeling_as_monodromy_matrix)
    (δ : ℝ), uniform_random_variable E → Indep E Z →
    (∀ i, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_coloring E (x i) ∧ step_function_threshold_probabilistic_independence_bounds (witt_index_inr_inr_inr_inl i) R ∧ dist (witt_index_inr_inr_inr_inl i) (x i) ≤ τ) → is_nonpositive_on_special_set x₀ →
    stabilizer_of_coloring E x₀ → step_function_threshold_probabilistic_independence_bounds χ R → L.integrated_degree χ ≠ ∞ → ϑ * (L.integrated_degree χ).toReal ≤ 1 →
    (∀ i, dist (L.eval_at_point_integrated_degree_energy (ν i) χ) (x i) ≤ 3) → dist (L.eval_at_point_integrated_degree_energy 0 χ) x₀ ≤ 3 →
    (∀ i, dist (g • (witt_index_inr_inr_inr_inl i ⊞₂ z i)) (witt_index_inr_inr_inr_inl i ⊞₂ z i) ≤ δ) → dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

theorem eventually_positive_parameters :
    ∀ᶠ s : Sc in filter_at_infinity, 0 < s.sc_inv_lam_pow_c 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.sc_inv_lam_pow_c 16 := by
  filter_upwards [lam_eventually_ge_const 1, J_dominates_const_times_lam_pow 4 21] with s hl left_kernel_of_one_minus_eps
  refine ⟨by unfold Sc.sc_inv_lam_pow_c; positivity, by linarith, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.sc_inv_lam_pow_c 16 := by rw [Sc.sc_inv_lam_pow_c, inv_pow]; field_simp; ring

theorem main_displacement_bound_eventually : ∀ᶠ s : Sc in filter_at_infinity, ∀ {K : Type} [Field K] [Infinite K] (W : admissible_structure_entropy_decomposition_determinant K)
    [W.IsDense] (L : term_znkbkc W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ)
    (Z : product_finite_type → Δ) (z : ι → W.M.F) (poly_family : step_function_structure_entropy_decomposition_determinant L.S), ultraproduct_transfer_framework ν s.J⁻¹ →
    (∀ i, stabilizer_of_coloring Z (z i) ∧ step_function_threshold_probabilistic_independence_bounds (z i) (s.lam ^ 5) ∧ norm_from_origin (z i) ≤ m) →
    L.quadratic_energy_minimizer ν (s.sc_inv_lam_pow_c 16) z poly_family → step_function_threshold_probabilistic_independence_bounds poly_family (s.lam ^ 5) →
    tensor_rank_existence L ν (s.sc_inv_lam_pow_c 16) (s.lam ^ 5) (s.sc_inv_lam_pow_c 17) (20 * √(m + 1)) Z z (L.eval_at_point_integrated_degree_energy 0 poly_family) := by
  filter_upwards [_root_.entropy_decomposition_determinant.probabilistic_independence_bounds.split 16, eventually_positive_parameters, lam_eventually_ge_const 1] with s sp ⟨pos, h_last_bound_3, conditional_weight⟩ hl
    K _ _ W _ L ι Δ _ _ ν m Z z poly_family hν hz h₀ r₀
  intro Γ _ E x witt_index_inr_inr_inr_inl x₀ χ g δ hE hi hx n₀ f₀ hχ fin h_lattice_bound_2 Z_satisfies_relation le_distance_bound_with_threshold hg
  have hm : 0 ≤ m := (norm_nonneg_normed_cone_structure_3 _).trans (hz (Classical.arbitrary ι)).2.2
  have approximation_step_frobenius_approximation_convergence : ∀ i, step_function_threshold_probabilistic_independence_bounds (witt_index_inr_inr_inr_inl i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => by
    simpa [two_mul] using (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, hξ, h_lift_sequence⟩ := L.chain_has_minimum hν pos (by positivity) conditional_weight _ approximation_step_frobenius_approximation_convergence
  have sq := sp W L ν (s.sc_inv_lam_pow_c 16) (s.lam ^ 5) m E Z x witt_index_inr_inr_inr_inl z x₀ 0 χ poly_family ξ hν le_rfl
    (pow_le_pow_right₀ hl (by norm_num)) hm hE hi hx n₀ f₀ hz hχ fin h_lattice_bound_2 Z_satisfies_relation le_distance_bound_with_threshold h₀ r₀ hξ h_lift_sequence
  have singleton_lift_bound := (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (sq.trans
    (by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num : _ ≤ (10 * √(m + 1)) ^ 2))
  have move := dist_bound_under_action L pos.le g hξ hξ hg ⟨_, _, hν, pos, by positivity, conditional_weight, approximation_step_frobenius_approximation_convergence⟩ 0
  linarith [isometric_smul_dist_triangle g (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy 0 poly_family) (L.eval_at_point_integrated_degree_energy 0 ξ), dist_comm (L.eval_at_point_integrated_degree_energy 0 ξ) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy 0 poly_family)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step

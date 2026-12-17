module

public import Proofs.lattice_projection_estimate
public import Proofs.valuation_sum_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
open normed_smul_metric_space

theorem isometric_smul_dist_bound {X : Type} [MetricSpace X] [MulAction equiv_relabeling_as_monodromy_matrix X] [IsIsometricSMul equiv_relabeling_as_monodromy_matrix X] (g : equiv_relabeling_as_monodromy_matrix) (x y : X) :
    dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, _root_.dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : admissible_structure_entropy_decomposition_determinant K} {ι Δ : Type} [Fintype ι]

def displacement_control_property (L : valuation_extension_structure W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : product_finite_type → Δ) (z : ι → W.M.F) (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : product_finite_type → Γ) (x witt_index_inr_inr_inr_inl : ι → W.M.F) (x₀ : W.M.F) (χ : step_function_structure_entropy_decomposition_determinant L.S) (g : equiv_relabeling_as_monodromy_matrix) (δ : ℝ),
    uniform_random_variable E → Indep E Z → (∀ i, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_fixed_point E (x i) ∧ step_function_bounded_support_probabilistic_independence_bounds (witt_index_inr_inr_inr_inl i) R ∧ dist (witt_index_inr_inr_inr_inl i) (x i) ≤ τ) → is_nonpositive_on_special_set x₀ →
    stabilizer_of_fixed_point E x₀ → step_function_bounded_support_probabilistic_independence_bounds χ R → L.integrated_degree χ ≠ ∞ → ϑ * (L.integrated_degree χ).toReal ≤ 1 → (∀ i, dist (L.eval_at_point_integrated_degree_energy (ν i) χ) (x i) ≤ 3) →
    dist (L.eval_at_point_integrated_degree_energy 0 χ) x₀ ≤ 3 → (∀ i, dist (g • (witt_index_inr_inr_inr_inl i ⊞₂ z i)) (witt_index_inr_inr_inr_inl i ⊞₂ z i) ≤ δ) →
    dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

theorem eventually_bounds_on_sc : ∀ᶠ s : Sc in good_filter, 0 < s.sc_inv_lam_pow_c 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.sc_inv_lam_pow_c 16 := by
  filter_upwards [eventually_c_le_lam 1, J_dominates_poly_in_lam 4 21] with s hl left_kernel_of_one_minus_eps
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.sc_inv_lam_pow_c; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.sc_inv_lam_pow_c 16 := by rw [Sc.sc_inv_lam_pow_c, inv_pow]; field_simp; ring

theorem eventually_main_estimate : ∀ᶠ s : Sc in good_filter, ∀ {K : Type} [Field K] [Infinite K] (W : admissible_structure_entropy_decomposition_determinant K) [W.IsDense]
    (L : valuation_extension_structure W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : product_finite_type → Δ)
    (z : ι → W.M.F) (poly_family : step_function_structure_entropy_decomposition_determinant L.S), ultraproduct_transfer_framework ν s.J⁻¹ → (∀ i, stabilizer_of_fixed_point Z (z i) ∧ step_function_bounded_support_probabilistic_independence_bounds (z i) (s.lam ^ 5) ∧ norm_from_origin (z i) ≤ m) →
    L.quadratic_energy_minimizer ν (s.sc_inv_lam_pow_c 16) z poly_family → step_function_bounded_support_probabilistic_independence_bounds poly_family (s.lam ^ 5) →
    displacement_control_property L ν (s.sc_inv_lam_pow_c 16) (s.lam ^ 5) (s.sc_inv_lam_pow_c 17) (20 * √(m + 1)) Z z (L.eval_at_point_integrated_degree_energy 0 poly_family) := by
  filter_upwards [split 16, eventually_bounds_on_sc, eventually_c_le_lam 1] with s hs ⟨h_threshold_pos, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z poly_family hν hz h₀ r₀
    Γ _ E x witt_index_inr_inr_inr_inl x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg of_target dist_bound_exact hg
  have hm : 0 ≤ m := (norm_nonneg_normed_cone_structure_2 _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, step_function_bounded_support_probabilistic_independence_bounds (witt_index_inr_inr_inr_inl i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.existence_of_optimal_center hν h_threshold_pos (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x witt_index_inr_inr_inr_inl z x₀ 0 χ poly_family ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg of_target dist_bound_exact h₀ r₀ h r
  have close' : dist (L.eval_at_point_integrated_degree_energy 0 ξ) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy 0 poly_family) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := lattice_point_distance_bound_probabilistic_independence_bounds L h_threshold_pos.le g h h hg ⟨_, _, hν, h_threshold_pos, by positivity, hπ, range⟩ 0
  linarith [isometric_smul_dist_bound g (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy 0 poly_family) (L.eval_at_point_integrated_degree_energy 0 ξ), dist_comm (L.eval_at_point_integrated_degree_energy 0 ξ) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy 0 poly_family)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation

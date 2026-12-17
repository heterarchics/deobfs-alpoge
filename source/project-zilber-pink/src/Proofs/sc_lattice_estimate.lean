module
public import Proofs.action_distance_split
public import Proofs.equidistribution_mean_bound
public import Proofs.schanuel_constants_filter
public import Proofs.sieve_lam_bound
public import Proofs.displacement_bound_eventually

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
variable [bounded_height_framework.domination_data_structure.OpSubgroupStructure]
open normed_smul_metric_space
section
variable {K : Type} [Field K] [Infinite K] {W : admissible_structure_entropy_decomposition_determinant K} {ι Δ : Type} [Fintype ι]
end
theorem _root_.bounded_height_framework.domination_data_structure.eventually_positive_parameters : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, 0 < s.sc_inv_lam_pow_c 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.sc_inv_lam_pow_c 16 := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_c_le_lam 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)),
    bounded_height_framework.domination_data_structure.lam_pow_a_le_j_eventually 4 21 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)) (bounded_height_framework.domination_data_structure.tower_10_pow_100 (by intro _ _; omega))] with s hl left_kernel_of_one_minus_eps
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.sc_inv_lam_pow_c; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.sc_inv_lam_pow_c 16 := by rw [Sc.sc_inv_lam_pow_c, inv_pow]; field_simp; ring
theorem _root_.bounded_height_framework.domination_data_structure.eventually_main_estimate : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ {K : Type} [Field K] [Infinite K] (W : admissible_structure_entropy_decomposition_determinant K) [W.IsDense]
    (L : term_znkbkc W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : saturation_set → Δ)
    (z : ι → W.M.F) (poly_family : step_function_structure_entropy_decomposition_determinant L.S), ultraproduct_transfer_framework ν s.J⁻¹ → (∀ i, stabilizer_of_coloring Z (z i) ∧ step_function_threshold_probabilistic_independence_bounds (z i) (s.lam ^ 5) ∧ p_adic_norm_formula (z i) ≤ m) →
    L.quadratic_energy_minimizer ν (s.sc_inv_lam_pow_c 16) z poly_family → step_function_threshold_probabilistic_independence_bounds poly_family (s.lam ^ 5) →
    displacement_bound_condition L ν (s.sc_inv_lam_pow_c 16) (s.lam ^ 5) (s.sc_inv_lam_pow_c 17) (20 * √(m + 1)) Z z (L.eval_at_point_integrated_degree_energy 0 poly_family) := by
  filter_upwards [bounded_height_framework.domination_data_structure.split 16 (bounded_height_framework.domination_data_structure.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.domination_data_structure.eventually_positive_parameters,
    bounded_height_framework.domination_data_structure.eventually_c_le_lam 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num))] with s hs ⟨h_threshold_pos, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z poly_family hν hz h₀ r₀
    Γ _ E x witt_index_inr_inr_inr_inl x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg Z_satisfies_relation le_distance_bound_with_threshold hg
  have hm : 0 ≤ m := (norm_nonneg_normed_cone_structure_3 _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, step_function_threshold_probabilistic_independence_bounds (witt_index_inr_inr_inr_inl i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.chain_has_minimum hν h_threshold_pos (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x witt_index_inr_inr_inr_inl z x₀ 0 χ poly_family ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg Z_satisfies_relation le_distance_bound_with_threshold h₀ r₀ h r
  have close' : dist (L.eval_at_point_integrated_degree_energy 0 ξ) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy 0 poly_family) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := dist_bound_under_action L h_threshold_pos.le g h h hg ⟨_, _, hν, h_threshold_pos, by positivity, hπ, range⟩ 0
  linarith [isometric_smul_dist_triangle g (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy 0 poly_family) (L.eval_at_point_integrated_degree_energy 0 ξ), dist_comm (L.eval_at_point_integrated_degree_energy 0 ξ) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy 0 poly_family)]
end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms

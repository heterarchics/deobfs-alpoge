module
public import Proofs.equidistribution_box_approximation
import Proofs.equidistribution_distance_bound
public import Proofs.schanuel_constants_filter
public import Proofs.action_distance_split

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework.domination_data_structure.OpSubgroupStructure]
open normed_smul_metric_space
variable {K : Type} [Field K] [Infinite K] {W : admissible_structure_entropy_decomposition_determinant K}
private theorem _root_.bounded_height_framework.domination_data_structure.eventually_bounded_lam_J (c : ℕ)
    (h_shift_bound_3 : 14 * c + 7 ≤ bounded_height_framework.domination_data_structure.OpSubgroupStructure.be) : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.sc_inv_lam_pow_c (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.sc_inv_lam_pow_c (c + 1) ^ 2 := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_c_le_lam 20 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)),
    bounded_height_framework.domination_data_structure.eventually_c_le_J 1 (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)),
    bounded_height_framework.domination_data_structure.lam_pow_a_le_j_eventually 64 (14 * c + 6) (bounded_height_framework.domination_data_structure.bound_by_million (by norm_num)) (bounded_height_framework.domination_data_structure.tower_10_pow_100 (by intro _ _; omega))] with s hl hJ₁ left_kernel_of_one_minus_eps
  clear h_shift_bound_3
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.sc_inv_lam_pow_c, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.sc_inv_lam_pow_c (c + 1) ^ 2 := by rw [Sc.sc_inv_lam_pow_c, inv_pow]; field_simp; ring
theorem _root_.bounded_height_framework.domination_data_structure.split (c : ℕ)
    (h_shift_bound_3 : 14 * c + 7 ≤ bounded_height_framework.domination_data_structure.OpSubgroupStructure.be) : ∀ᶠ s : Sc in bounded_height_framework.domination_data_structure.good_filter, ∀ {K : Type} [Field K] [Infinite K] (W : admissible_structure_entropy_decomposition_determinant K) [W.IsDense]
    (L : term_znkbkc W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : saturation_set → Γ) (Z : saturation_set → Δ) (x witt_index_inr_inr_inr_inl z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ poly_family ξ : step_function_structure_entropy_decomposition_determinant L.S),
    ultraproduct_transfer_framework ν s.J⁻¹ → s.sc_inv_lam_pow_c c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → proper_analytic_action_data E → Indep E Z →
    (∀ i, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_coloring E (x i) ∧ step_function_threshold_probabilistic_independence_bounds (witt_index_inr_inr_inr_inl i) R ∧ dist (witt_index_inr_inr_inr_inl i) (x i) ≤ s.sc_inv_lam_pow_c (c + 1)) → is_nonpositive_on_special_set x₀ → stabilizer_of_coloring E x₀ →
    (∀ i, stabilizer_of_coloring Z (z i) ∧ step_function_threshold_probabilistic_independence_bounds (z i) R ∧ p_adic_norm_formula (z i) ≤ m) →
    step_function_threshold_probabilistic_independence_bounds χ R → L.integrated_degree χ ≠ ∞ → ϑ * (L.integrated_degree χ).toReal ≤ 1 →
    (∀ i, dist (L.eval_at_point_integrated_degree_energy (ν i) χ) (x i) ≤ 3) → dist (L.eval_at_point_integrated_degree_energy c₀ χ) x₀ ≤ 3 →
    L.quadratic_energy_minimizer ν ϑ z poly_family → step_function_threshold_probabilistic_independence_bounds poly_family R → L.quadratic_energy_minimizer ν ϑ (fun i => witt_index_inr_inr_inr_inl i ⊞₂ z i) ξ → step_function_threshold_probabilistic_independence_bounds ξ (2 * R) →
    dist (L.eval_at_point_integrated_degree_energy c₀ ξ) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [bounded_height_framework.domination_data_structure.eventually_bounded_lam_J c (bounded_height_framework.domination_data_structure.tower_10_pow_100 (by intro _ _; omega))] with s ⟨hl, left_kernel_of_one_minus_eps, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x witt_index_inr_inr_inr_inl z x₀ c₀ χ poly_family ξ
    hν h_threshold_pos hR _ hE hi hx n₀ f₀ hz hχ fin h_lattice_bound_4 Z_satisfies_relation le_distance_bound_with_threshold h₀ r₀ h r
  clear h_shift_bound_3
  have pos : 0 < s.lam := by linarith
  have h_nonneg_30 : 0 ≤ ϑ := le_trans (by unfold Sc.sc_inv_lam_pow_c; positivity) h_threshold_pos
  have lower_bound_2 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h_threshold_pos (by positivity))
    rw [Sc.sc_inv_lam_pow_c, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.sc_inv_lam_pow_c (c + 1) ≤ 1 / 20 := by
    rw [Sc.sc_inv_lam_pow_c, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact weight_data_structure_analytic_structural_axioms.dist_squared_bound_equidistribution_approximation hν (by positivity) (one_le_pow₀ (by linarith)) lower_bound_2 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin h_lattice_bound_4
    Z_satisfies_relation le_distance_bound_with_threshold h₀ r₀ (membership_preserved_under_action L h_nonneg_30 (fun i => (hz i).1) h₀) h r
end entropy_decomposition_determinant.probabilistic_independence_bounds

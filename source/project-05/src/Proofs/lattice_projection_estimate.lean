module

public import Proofs.box_approximation_existence
import Proofs.lattice_distance_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {K : Type} [Field K] [Infinite K] {W : admissible_structure_entropy_decomposition_determinant K}

theorem lattice_point_distance_bound_probabilistic_independence_bounds (L : valuation_extension_structure W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (h_threshold_pos : 0 ≤ ϑ)
    (g : equiv_relabeling_as_monodromy_matrix) {z z' : ι → W.M.F} {ξ index_map_2 : step_function_structure_entropy_decomposition_determinant L.S} (h : L.quadratic_energy_minimizer ν ϑ z ξ) (h' : L.quadratic_energy_minimizer ν ϑ z' index_map_2) {δ : ℝ}
    (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, ultraproduct_transfer_framework ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, step_function_bounded_support_probabilistic_independence_bounds (z i) R) (c : K) :
    dist (g • L.eval_at_point_integrated_degree_energy c ξ) (L.eval_at_point_integrated_degree_energy c index_map_2) ≤ δ := by
  obtain ⟨π, R, hν, pos, hR, hπ, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, push⟩ := specialization_data_local_embedding_approximation.exists_action_lift L g
  obtain ⟨ζ, hζ, -⟩ := L.existence_of_optimal_center hν pos hR hπ (fun i => g • z i) fun i => (group_action_preserves_conditions (δ := 0) g).1 (hz i)
  rw [← ev, ← push ν ϑ z ξ ζ h_threshold_pos h hζ]
  exact (L.shift_is_nonexpansive_integrated_degree_energy_2 c ζ index_map_2).trans ((hζ.realized_L_lipschitz h').trans (Finset.expect_le Finset.univ_nonempty fun i _ => hd i))
theorem lattice_projection_preserves_membership (L : valuation_extension_structure W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (h_threshold_pos : 0 ≤ ϑ)
    {Z : product_finite_type → Γ} {z : ι → W.M.F} (hz : ∀ i, stabilizer_of_fixed_point Z (z i)) {ξ : step_function_structure_entropy_decomposition_determinant L.S} (h : L.quadratic_energy_minimizer ν ϑ z ξ) (c : K) :
    stabilizer_of_fixed_point Z (L.eval_at_point_integrated_degree_energy c ξ) := fun g hg => by
  obtain ⟨Ψ, ev, -, -, push⟩ := specialization_data_local_embedding_approximation.exists_action_lift L g
  rw [← ev, ← push ν ϑ z ξ ξ h_threshold_pos h (by simpa only [hz _ g hg] using h)]

private theorem sc_eventually_lam_bound (c : ℕ) : ∀ᶠ s : Sc in good_filter, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.sc_inv_lam_pow_c (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.sc_inv_lam_pow_c (c + 1) ^ 2 := by
  filter_upwards [eventually_c_le_lam 20, eventually_c_le_J 1, J_dominates_poly_in_lam 64 (14 * c + 6)] with s hl hJ₁ left_kernel_of_one_minus_eps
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

theorem split (c : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ {K : Type} [Field K] [Infinite K] (W : admissible_structure_entropy_decomposition_determinant K) [W.IsDense]
    (L : valuation_extension_structure W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : product_finite_type → Γ) (Z : product_finite_type → Δ) (x witt_index_inr_inr_inr_inl z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ poly_family ξ : step_function_structure_entropy_decomposition_determinant L.S),
    ultraproduct_transfer_framework ν s.J⁻¹ → s.sc_inv_lam_pow_c c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → uniform_random_variable E → Indep E Z →
    (∀ i, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_fixed_point E (x i) ∧ step_function_bounded_support_probabilistic_independence_bounds (witt_index_inr_inr_inr_inl i) R ∧ dist (witt_index_inr_inr_inr_inl i) (x i) ≤ s.sc_inv_lam_pow_c (c + 1)) → is_nonpositive_on_special_set x₀ → stabilizer_of_fixed_point E x₀ →
    (∀ i, stabilizer_of_fixed_point Z (z i) ∧ step_function_bounded_support_probabilistic_independence_bounds (z i) R ∧ norm_from_origin (z i) ≤ m) →
    step_function_bounded_support_probabilistic_independence_bounds χ R → L.integrated_degree χ ≠ ∞ → ϑ * (L.integrated_degree χ).toReal ≤ 1 →
    (∀ i, dist (L.eval_at_point_integrated_degree_energy (ν i) χ) (x i) ≤ 3) → dist (L.eval_at_point_integrated_degree_energy c₀ χ) x₀ ≤ 3 →
    L.quadratic_energy_minimizer ν ϑ z poly_family → step_function_bounded_support_probabilistic_independence_bounds poly_family R → L.quadratic_energy_minimizer ν ϑ (fun i => witt_index_inr_inr_inr_inl i ⊞₂ z i) ξ → step_function_bounded_support_probabilistic_independence_bounds ξ (2 * R) →
    dist (L.eval_at_point_integrated_degree_energy c₀ ξ) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [sc_eventually_lam_bound c] with s ⟨hl, left_kernel_of_one_minus_eps, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x witt_index_inr_inr_inr_inl z x₀ c₀ χ poly_family ξ
    hν h_threshold_pos hR _ hE hi hx n₀ f₀ hz hχ fin h_lattice_bound of_target dist_bound_exact h₀ r₀ h r
  have pos : 0 < s.lam := by linarith
  have h_nonneg_22 : 0 ≤ ϑ := le_trans (by unfold Sc.sc_inv_lam_pow_c; positivity) h_threshold_pos
  have lower_bound_2 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h_threshold_pos (by positivity))
    rw [Sc.sc_inv_lam_pow_c, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.sc_inv_lam_pow_c (c + 1) ≤ 1 / 20 := by
    rw [Sc.sc_inv_lam_pow_c, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact specialization_data_local_embedding_approximation.lattice_dist_bound hν (by positivity) (one_le_pow₀ (by linarith)) lower_bound_2 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin h_lattice_bound
    of_target dist_bound_exact h₀ r₀ (lattice_projection_preserves_membership L h_nonneg_22 (fun i => (hz i).1) h₀) h r

end entropy_decomposition_determinant.probabilistic_independence_bounds

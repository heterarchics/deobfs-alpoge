module

public import Proofs.equidistribution_box_approx
import Proofs.equidistribution_distance_bound

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (term_znkbkc step_function_threshold_probabilistic_independence_bounds ultraproduct_transfer_framework smul_preserves_truncation_and)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc (sc_inv_lam_pow_c)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Sc
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms (pi_group_action_lift dist_squared_bound_equidistribution_approximation)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {K : Type} [Field K] [Infinite K] {W : admissible_structure_entropy_decomposition_determinant K}

theorem dist_bound_under_action (L : term_znkbkc W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ}
    (h_threshold_pos : 0 ≤ ϑ) (g : equiv_relabeling_as_monodromy_matrix) {z z' : ι → W.M.F} {ξ index_map_2 : step_function_structure_entropy_decomposition_determinant L.S} (h : L.quadratic_energy_minimizer ν ϑ z ξ)
    (h' : L.quadratic_energy_minimizer ν ϑ z' index_map_2) {δ : ℝ} (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, ultraproduct_transfer_framework ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, step_function_threshold_probabilistic_independence_bounds (z i) R) (c : K) :
    dist (g • L.eval_at_point_integrated_degree_energy c ξ) (L.eval_at_point_integrated_degree_energy c index_map_2) ≤ δ := by
  obtain ⟨π, R, hν, h_nonneg_30, hR, h_pi_in_sq, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, uniq⟩ := weight_data_structure_analytic_structural_axioms.pi_group_action_lift L g
  obtain ⟨ζ, hζ, -⟩ := L.chain_has_minimum hν h_nonneg_30 hR h_pi_in_sq (fun i => g • z i)
    fun i => (smul_preserves_truncation_and g (δ := 0)).1 (hz i)
  rw [← ev, ← uniq ν ϑ z ξ ζ h_threshold_pos h hζ]
  exact (L.shift_is_nonexpansive_integrated_degree_energy_3 c _ _).trans <| (hζ.minimizer_stability h').trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => hd i

theorem membership_preserved_under_action (L : term_znkbkc W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ : ℝ} (h_threshold_pos : 0 ≤ ϑ) {Z : saturation_set → Γ} {z : ι → W.M.F} (hz : ∀ i, stabilizer_of_coloring Z (z i)) {ξ : step_function_structure_entropy_decomposition_determinant L.S}
    (h : L.quadratic_energy_minimizer ν ϑ z ξ) (c : K) : stabilizer_of_coloring Z (L.eval_at_point_integrated_degree_energy c ξ) := by
  intro g hg
  obtain ⟨Ψ, ev, -, -, uniq⟩ := weight_data_structure_analytic_structural_axioms.pi_group_action_lift L g
  have e : (fun i => g • z i) = z := funext fun i => hz i g hg
  rw [← ev, ← uniq ν ϑ z ξ ξ h_threshold_pos h (by rwa [e])]

private theorem eventually_bounded_lam_J (c : ℕ) : ∀ᶠ s : Sc in good_filter, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.sc_inv_lam_pow_c (c + 1) ^ 2 ∧
    16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.sc_inv_lam_pow_c (c + 1) ^ 2 := by
  filter_upwards [eventually_c_le_lam 20, lam_pow_a_le_j_eventually 64 (14 * c + 6)] with s hl left_kernel_of_one_minus_eps
  have h_last_bound_4 : 0 < s.lam := by linarith
  have hN := Nat.ceil_lt_add_one (by positivity : 0 ≤ s.lam ^ (4 * c + 2))
  have j_squared_eq_neg_one : 0 < s.J := lt_of_lt_of_le (by positivity) left_kernel_of_one_minus_eps
  refine ⟨hl, j_squared_eq_neg_one, ⌈s.lam ^ (4 * c + 2)⌉₊,
    Nat.ceil_pos.2 (by positivity), ?_, ?_⟩ <;> rw [Sc.sc_inv_lam_pow_c, inv_pow] <;> field_simp
  · rw [show (s.lam ^ c) ^ 2 * (s.lam ^ (c + 1)) ^ 2 = s.lam ^ (4 * c + 2) by ring]
    exact Nat.le_ceil _
  calc _ ≤ 16 * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 * (s.lam ^ (c + 1)) ^ 2 := by
        gcongr; linarith [one_le_pow₀ (n := 4 * c + 2) (by linarith : 1 ≤ s.lam)]
    _ = 64 * s.lam ^ (14 * c + 6) := by ring
    _ ≤ s.J := left_kernel_of_one_minus_eps

theorem split (c : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ {K : Type} [Field K] [Infinite K] (W : admissible_structure_entropy_decomposition_determinant K)
    [W.IsDense] (L : term_znkbkc W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ]
    (ν : ι → K) (ϑ R m : ℝ) (E : saturation_set → Γ) (Z : saturation_set → Δ) (x witt_index_inr_inr_inr_inl z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K)
    (χ poly_family ξ : step_function_structure_entropy_decomposition_determinant L.S),
    ultraproduct_transfer_framework ν s.J⁻¹ → s.sc_inv_lam_pow_c c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → proper_analytic_action_data E → Indep E Z →
    (∀ i, is_nonpositive_on_special_set (x i) ∧ stabilizer_of_coloring E (x i) ∧ step_function_threshold_probabilistic_independence_bounds (witt_index_inr_inr_inr_inl i) R ∧ dist (witt_index_inr_inr_inr_inl i) (x i) ≤ s.sc_inv_lam_pow_c (c + 1)) →
    is_nonpositive_on_special_set x₀ → stabilizer_of_coloring E x₀ → (∀ i, stabilizer_of_coloring Z (z i) ∧ step_function_threshold_probabilistic_independence_bounds (z i) R ∧ p_adic_norm_formula (z i) ≤ m) →
    step_function_threshold_probabilistic_independence_bounds χ R → L.integrated_degree χ ≠ ∞ → ϑ * (L.integrated_degree χ).toReal ≤ 1 →
    (∀ i, dist (L.eval_at_point_integrated_degree_energy (ν i) χ) (x i) ≤ 3) → dist (L.eval_at_point_integrated_degree_energy c₀ χ) x₀ ≤ 3 →
    L.quadratic_energy_minimizer ν ϑ z poly_family → step_function_threshold_probabilistic_independence_bounds poly_family R → L.quadratic_energy_minimizer ν ϑ (fun i => witt_index_inr_inr_inr_inl i ⊞₂ z i) ξ → step_function_threshold_probabilistic_independence_bounds ξ (2 * R) →
    dist (L.eval_at_point_integrated_degree_energy c₀ ξ) (x₀ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [eventually_bounded_lam_J c] with s ⟨hl, left_kernel_of_one_minus_eps, N, hN, hκ, hε⟩
  intro K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x witt_index_inr_inr_inr_inl z x₀ c₀ χ poly_family ξ hν h_threshold_pos hR hm hE hi hx n₀ f₀ hz hχ fin
    h_lattice_bound_4 Z_satisfies_relation le_distance_bound_with_threshold h₀ r₀ h r
  have h_last_bound_4 : 0 < s.lam := by linarith
  have one : s.sc_inv_lam_pow_c c * s.lam ^ c = 1 := by rw [Sc.sc_inv_lam_pow_c, ← mul_pow, inv_mul_cancel₀ h_last_bound_4.ne', one_pow]
  refine weight_data_structure_analytic_structural_axioms.dist_squared_bound_equidistribution_approximation hν (inv_nonneg.2 left_kernel_of_one_minus_eps.le) (one_le_pow₀ (by linarith))
    (one.symm.le.trans (mul_le_mul_of_nonneg_right h_threshold_pos (pow_nonneg h_last_bound_4.le c))) hR ?_ hN hκ hε hE hi
    hx n₀ f₀ hz hχ fin h_lattice_bound_4 Z_satisfies_relation le_distance_bound_with_threshold h₀ r₀
    (membership_preserved_under_action L ((pow_nonneg (inv_nonneg.2 h_last_bound_4.le) c).trans h_threshold_pos) (fun i => (hz i).1) h₀) h r
  rw [Sc.sc_inv_lam_pow_c, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h_last_bound_4.ne', one_pow, one_mul, one_div]
  exact inv_anti₀ (by norm_num) hl

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds

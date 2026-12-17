module

public import Proofs.height_quadratic_bound

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
variable {R : ultrafilter_growth_data} {S : mirror_pair_structure R}

theorem quadratic_inequality_bound_arithmetic_config_height_2 {n X m drop_prefix_x k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * drop_prefix_x * n ≤ X * n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * drop_prefix_x * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have pos : 0 < k + 1 := by linarith
  rw [le_div_iff₀ pos]
  have e : (n ^ 2 - m - (m / (k + 1) + (k + 2) * drop_prefix_x * n)) * (k + 1) =
      (k + 1) * n ^ 2 - (k + 2) * (m + (k + 1) * drop_prefix_x * n) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 2)
  rw [e]
  nlinarith [sq_nonneg ((k + 1) * n - X)]

theorem lipschitz_bound_via_map {v : S.embedding_data_witness_weighted_valuation_2} (h : v.entropy_admissibility) (x z z' : S.X) :
    v.eval_right_branch x (v.ν z) - v.eval_right_branch x (v.ν z') ≤ poly_resultant x * dist z z' := by
  have zero : ∀ p, v.eval_right_branch 0 p = 0 := fun p => by simpa [normed_lattice_class.zero_smul'] using h.b_scalar_linearity 0 x p
  have := h.bilinear_form_difference_bound_restricted_product_l2_action x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.lipschitz_2 z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → indexed_integer_family_abbrev} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem succ_construction (hn : 0 < R.n) {𝔭 : place_type_measure_minkowski_constructions} (kernel_nonzero : α ≠ γ) (morphism_evaluation_at_points : R.indexed_family_independence Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (h_intro_var_7 : 𝔭.valid_encoding_structure_conditional_midpoint_protocol R)
    (hw : interleave_condition (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ low_level_map_evaluation_maps_and_complement_decomposition_2, R.distribution_approximation (𝔭.submodule_x (Z α) (Z γ)) low_level_map_evaluation_maps_and_complement_decomposition_2)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let drop_prefix_x := dist z₀ (S.is_unit_dilation a z₀)
    let m := top_val R.n S.κ (fun j => w (α, j)) - top_val R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.submodule_x (Z α) (Z γ))) w) ≤ drop_prefix_x + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (poly_resultant z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * drop_prefix_x * poly_resultant z₀) ≤
        𝔭.depth R * (S.eval_sparse_power_series 𝔭).eval_right_branch x ((S.eval_sparse_power_series 𝔭).ν z₀) := by
  intro z₀ drop_prefix_x m
  obtain ⟨F⟩ := S.siegel_lemma_nonempty morphism_evaluation_at_points kernel_nonzero hz w (neg_indices_injective_mod_p k) a
  rw [p_map_decomposition] at hL ⊢
  obtain ⟨x, y, hy, e, lower, upper, of_target⟩ := S.main_existence_theorem_witness_weighted_valuation_3 hn F morphism_evaluation_at_points kernel_nonzero k.succ_pos (neg_indices_injective_mod_p k) hw 𝔭.wt_sum (den 𝔭)
    (num_den_coprime_to_R h_intro_var_7).1 (num_den_coprime_to_R h_intro_var_7).2 (num_den_coprime_eventually h_intro_var_7 k) hL
  have pos : (0 : ℝ) < k + 1 := by positivity
  have depth := (depth_tendsto_nonneg h_intro_var_7).2
  have f_is_additive := S.f_is_additive h_intro_var_7
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by exact_mod_cast of_target, ?_⟩
  push_cast at lower upper
  have main := div_le_div_of_nonneg_right (general_depth_height_inequality_arithmetic_config_height_2 F h_intro_var_7 hy e) pos.le
  have product_upper_set := mul_le_mul_of_nonneg_left (quadratic_inequality_bound_arithmetic_config_height_2 k.cast_nonneg lower) depth
  have move : (S.eval_sparse_power_series 𝔭).eval_right_branch x ((S.eval_sparse_power_series 𝔭).ν (S.is_unit_dilation a z₀)) / (k + 1) ≤
      (S.eval_sparse_power_series 𝔭).eval_right_branch x ((S.eval_sparse_power_series 𝔭).ν z₀) / (k + 1) + drop_prefix_x * poly_resultant z₀ := by
    have realized_L_lipschitz := lipschitz_bound_via_map f_is_additive x (S.is_unit_dilation a z₀) z₀
    rw [dist_comm] at realized_L_lipschitz
    have := mul_le_mul_of_nonneg_right upper (dist_nonneg : 0 ≤ drop_prefix_x)
    rw [div_add' _ _ _ pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  have perm_invariant_step_sum := mul_le_mul_of_nonneg_left move depth
  have split : (𝔭.depth R * poly_resultant x ^ 2 - k * (𝔭.depth R * poly_resultant z₀ * poly_resultant x) + S.D x - (k + 1) * S.D z₀) / (k + 1) =
      𝔭.depth R * ((poly_resultant x ^ 2 - k * (poly_resultant z₀ * poly_resultant x)) / (k + 1)) + S.D x / (k + 1) - S.D z₀ := by
    field_simp
  rw [split, mul_div_assoc] at main
  rw [S.D_smul_scaling, f_is_additive.b_scalar_linearity]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div]
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height

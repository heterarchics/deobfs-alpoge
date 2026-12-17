import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.compatible_shift_sequences

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ}

private theorem condition_monotone_in_p (hM : encoding_monotone_in_cost) (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function}
    {p p' m : ℝ} (h : good_tuple_structure_truncated_gauge_approximation S Z p m) (hp : p ≤ p') : good_tuple_structure_truncated_gauge_approximation S Z p' m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP theta_in_nonunits
  exact ⟨E, hM _ Z E p p' hE hp⟩

private theorem condition_invariant_under_transform (h_eval_property : encoding_invariant_under_renaming_approximation_framework) (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → integer_valued_function}
    {p m : ℝ} (h : good_tuple_structure_truncated_gauge_approximation S Z p m) (hL : ∀ α, Loc (Z α)) (g : exists_renaming_subgroup) : good_tuple_structure_truncated_gauge_approximation S (transformed_process g Z) p m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP theta_in_nonunits
  exact ⟨_, h_eval_property _ Z E p hE hL g⟩

private theorem condition_shifted_by_pi (hO : encoding_additive_under_closeness_approximation_framework) (S : chain_threshold_structure d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z Z' : σ → integer_valued_function}
    {p m π : ℝ} (h : good_tuple_structure_truncated_gauge_approximation S Z p m) (morphism_evaluation_at_points : exists_nonvanishing_homogeneous Z Z' π) : good_tuple_structure_truncated_gauge_approximation S Z' (p + π) m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP theta_in_nonunits => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP theta_in_nonunits
  exact ⟨E, hO _ Z Z' E p π hE morphism_evaluation_at_points⟩

theorem prop_a_implies_i_assembly : prop_a_implies_approximation_with_transfer := by
  intro trivial_opaque_structure_instance A d n K hK σ _ _ Z Z' z g hC hz hcard
  obtain ⟨h_total_deg_zero, -⟩ := trivial_opaque_structure_instance.rep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, eval_linear_fiber_at_infinity, h_eval_property, -, -, -, -, -, -, h_approx_monotone, -, -, -, -⟩ := trivial_opaque_structure_instance.var
  have hsum : ∑ α, 2 * Real.exp (n * K.S.linear_poly_t - z α) ≤ K.π := by
    calc ∑ α, 2 * Real.exp (n * K.S.linear_poly_t - z α) ≤ ∑ _α : σ, 2 * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) :=
          Finset.sum_le_sum fun α _ => by
            have := hz α
            gcongr
      _ = (Fintype.card σ : ℝ) * (2 * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K.Q : ℝ) ^ 15 * (2 * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param)) := by
          have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
          have := Real.exp_pos (n * K.S.linear_poly_t - K.growth_rate_param)
          gcongr
      _ = 2 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by ring
      _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) := by
          have h₁ := hK.hundred_q_pow_i_le_q_pow_j (i := 15) (j := 60) (by norm_num)
          have h₂ := hK.q_pow_pos 15
          have h₃ := Real.exp_pos (n * K.S.linear_poly_t - K.growth_rate_param)
          gcongr
          linarith
      _ ≤ K.π := hK.normalized_squared_norm.2.2
  have hπ := hK.normalized_squared_norm.1
  have h₀ := h_total_deg_zero K.S Z z 0 hC
  have h₁ : good_tuple_structure_truncated_gauge_approximation K.S Z K.π 0 := condition_monotone_in_p h_approx_monotone K.S h₀ (by linarith)
  refine ⟨h₁, condition_monotone_in_p h_approx_monotone K.S h₁ (by linarith), fun hZ' => ?_⟩
  exact condition_monotone_in_p h_approx_monotone K.S (condition_shifted_by_pi eval_linear_fiber_at_infinity K.S (condition_invariant_under_transform h_eval_property K.S h₁ hC.1 g) hZ') (by linarith)

end bounded_height_framework.E.ultrafilter_limit_structure_reduction_valuation_roth

import Proofs.diophantine_approximation_estimates

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (negated_fin_embedding)

namespace norm_metric_bounds

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X]

theorem triangle_ineq_x (x y : X) : p_adic_norm_formula x ≤ p_adic_norm_formula y + dist x y := by
  unfold p_adic_norm_formula
  linarith [dist_triangle x y 0]

theorem metric_bound_by_product (x y : X) : fin_sum_inclusion x y ≤ p_adic_norm_formula x * p_adic_norm_formula y := by
  have h₁ := triangle_ineq_x x y
  have h₂ := triangle_ineq_x y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (p_adic_norm_formula x - p_adic_norm_formula y)) * (dist x y + (p_adic_norm_formula x - p_adic_norm_formula y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold fin_sum_inclusion
  nlinarith

end norm_metric_bounds

open norm_metric_bounds in
theorem main_implication_one_coordinate_bound : norm_metric_bounds := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he boolean_component_weight
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have h_t_pos : (0 : ℝ) < t := by linarith [hR.tower_one_lower_bound]
  have h_div_le_one : 3 / t ≤ 1 := by rw [div_le_one h_t_pos]; linarith [hR.tower_one_lower_bound]
  have ratio_nonneg_2 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := triangle_ineq_x (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have mu_pos : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (negated_fin_embedding _ v))) - gap_product η l / (ν - 1) ≤
      p_adic_norm_formula (one_point_weighted_sum_probabilistic_independence_bounds p (negated_fin_embedding _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (boolean_component_weight v).2.2.1).trans (metric_bound_by_product _ _)
    rw [(hγ σ).1, mul_comm (p_adic_norm_formula _)] at h
    exact le_of_mul_le_mul_left h mu_pos
  have extended_node_to_base : ∀ v, p_adic_norm_formula (a v) - μ + dist (a v) (γ (negated_fin_embedding _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, fr_implies_property, -, ha⟩ := boolean_component_weight v
    obtain ⟨w_embedding, embedding_negation, -⟩ := hγ (negated_fin_embedding _ v)
    have ext_implies_cohomological_dimension_growth_bound := (hq (negated_fin_embedding _ v)).1
    have h_dist_bound_5 : dist (y v) (γ (negated_fin_embedding _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (negated_fin_embedding _ v)) (γ (negated_fin_embedding _ v)), dist_comm (q (negated_fin_embedding _ v)) (γ (negated_fin_embedding _ v))]
    have hay := triangle_ineq_x (a v) (weight_nnratio v • y v)
    have dist_triangle_ineq_2 := dist_triangle (a v) (weight_nnratio v • y v) (γ (negated_fin_embedding _ v))
    unfold weight_nnratio at hay dist_triangle_ineq_2 ha
    split_ifs at hay dist_triangle_ineq_2 ha ⊢ with global_presentation_existence_conjecture_trivial
    · rw [one_smul] at hay dist_triangle_ineq_2 ha
      have hr := triangle_ineq_x (y v) (q (negated_fin_embedding _ v))
      rw [hy, ext_implies_cohomological_dimension_growth_bound] at hr
      rw [hy] at hay
      linarith
    · have half_r_s_eq := hH (γ (negated_fin_embedding _ v)) (y v) e ν (by linarith) (by linarith) (by rw [w_embedding]; linarith)
      rw [normed_smul_metric_space.norm_smul_nnreal, hy] at hay
      rw [hy] at half_r_s_eq
      push_cast at hay half_r_s_eq
      linarith
  have hsum : ∑ v : Fin (ceiling_of_t_to_seventh t + 2), (p_adic_norm_formula (a v) - μ + dist (a v) (γ (negated_fin_embedding _ v))) ≤
      2 * (2 * e + 2 * r₀) + ceiling_of_t_to_seventh t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => extended_node_to_base v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, p_adic_norm_formula (a v) - ∑ v, (μ - dist (a v) (γ (negated_fin_embedding _ v))) =
      ∑ v, (p_adic_norm_formula (a v) - μ + dist (a v) (γ (negated_fin_embedding _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_sq_bound_2 : error_bound_expression_main_result_estimates_2 t η l ν e (2 * r₀) =
      gap_product η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + ceiling_of_t_to_seventh t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold error_bound_expression_main_result_estimates_2
    ring
  rw [h_sq_bound_2]
  linarith

end bounded_height_framework.E.main_result_estimates

import Proofs.diophantine_approximation_estimates

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (pair_index_to_nat)

namespace norm_metric_bounds

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X]

theorem norm_triangle_inequality_metric_norm_inequalities (x y : X) : norm_from_origin x ≤ norm_from_origin y + dist x y := by
  unfold norm_from_origin
  linarith [dist_triangle x y 0]

theorem metric_bound_by_product (x y : X) : inner_product_form x y ≤ norm_from_origin x * norm_from_origin y := by
  have h₁ := norm_triangle_inequality_metric_norm_inequalities x y
  have h₂ := norm_triangle_inequality_metric_norm_inequalities y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (norm_from_origin x - norm_from_origin y)) * (dist x y + (norm_from_origin x - norm_from_origin y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold inner_product_form
  nlinarith

end norm_metric_bounds

open norm_metric_bounds in
theorem main_implication_one_coordinate_bound : norm_metric_bounds := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he boolean_component_weight
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have h_t_pos : (0 : ℝ) < t := by linarith [hR.sigma_tendsto_at_top]
  have h_div_le_one : 3 / t ≤ 1 := by rw [div_le_one h_t_pos]; linarith [hR.sigma_tendsto_at_top]
  have ratio_nonneg : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := norm_triangle_inequality_metric_norm_inequalities (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have mu_pos : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (pair_index_to_nat _ v))) - gap_product η l / (ν - 1) ≤
      norm_from_origin (morphism_evaluation_at_points p (pair_index_to_nat _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (boolean_component_weight v).2.2.1).trans (metric_bound_by_product _ _)
    rw [(hγ σ).1, mul_comm (norm_from_origin _)] at h
    exact le_of_mul_le_mul_left h mu_pos
  have extended_node_to_base : ∀ v, norm_from_origin (a v) - μ + dist (a v) (γ (pair_index_to_nat _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, fr_implies_property, -, ha⟩ := boolean_component_weight v
    obtain ⟨w_embedding, embedding_negation, -⟩ := hγ (pair_index_to_nat _ v)
    have ext_implies_cohomological_dimension_growth_bound := (hq (pair_index_to_nat _ v)).1
    have h_dist_bound_3 : dist (y v) (γ (pair_index_to_nat _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (pair_index_to_nat _ v)) (γ (pair_index_to_nat _ v)), dist_comm (q (pair_index_to_nat _ v)) (γ (pair_index_to_nat _ v))]
    have hay := norm_triangle_inequality_metric_norm_inequalities (a v) (per_vertex_budget v • y v)
    have dist_triangle_ineq := dist_triangle (a v) (per_vertex_budget v • y v) (γ (pair_index_to_nat _ v))
    unfold per_vertex_budget at hay dist_triangle_ineq ha
    split_ifs at hay dist_triangle_ineq ha ⊢ with global_presentation_existence_conjecture_trivial
    · rw [one_smul] at hay dist_triangle_ineq ha
      have hr := norm_triangle_inequality_metric_norm_inequalities (y v) (q (pair_index_to_nat _ v))
      rw [hy, ext_implies_cohomological_dimension_growth_bound] at hr
      rw [hy] at hay
      linarith
    · have half_r_s_eq := hH (γ (pair_index_to_nat _ v)) (y v) e ν (by linarith) (by linarith) (by rw [w_embedding]; linarith)
      rw [normed_smul_metric_space.norm_smul_normed_cone_structure, hy] at hay
      rw [hy] at half_r_s_eq
      push_cast at hay half_r_s_eq
      linarith
  have hsum : ∑ v : Fin (exists_dyadic_partition t + 2), (norm_from_origin (a v) - μ + dist (a v) (γ (pair_index_to_nat _ v))) ≤
      2 * (2 * e + 2 * r₀) + exists_dyadic_partition t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => extended_node_to_base v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, norm_from_origin (a v) - ∑ v, (μ - dist (a v) (γ (pair_index_to_nat _ v))) =
      ∑ v, (norm_from_origin (a v) - μ + dist (a v) (γ (pair_index_to_nat _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_sq_bound_2 : error_bound_expression_main_result_estimates_2 t η l ν e (2 * r₀) =
      gap_product η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + exists_dyadic_partition t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold error_bound_expression_main_result_estimates_2
    ring
  rw [h_sq_bound_2]
  linarith

end bounded_height_framework.E.main_result_estimates

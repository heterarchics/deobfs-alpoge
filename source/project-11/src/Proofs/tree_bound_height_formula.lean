import Proofs.inductive_power_tower_props
import Proofs.power_of_two_sieve_bound
import Proofs.diophantine_approximation_6

namespace bounded_height_framework.counting_degree_bounds
def polynomial_growth_bound_diophantine_height_bounds_3 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def bound_formula_diophantine_height_bounds_4 (c n E k : ℕ) : ℕ := (k + 1) * power_of_two_bounds_2.error_bound_expression_power_of_two_bounds c n E ^ 2
def auxiliary_bound_diophantine_height_bounds_4 (a s n k : ℕ) : ℕ :=
  bound_formula_diophantine_height_bounds_4 ((2 * s + 3) * a) n (power_of_two_bounds_2.power_bound_expression s k) (adelic_transcendence_setup.bounding_function_s a s n k)
def ceiling_bound (a s n k : ℕ) : ℕ := (polynomial_growth_bound_diophantine_height_bounds_3 (auxiliary_bound_diophantine_height_bounds_4 a s n k) + 1) * adelic_transcendence_setup.bounding_function_s a s n k
end bounded_height_framework.counting_degree_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.counting_degree_bounds
open power_of_two_bounds_2

section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions E E.main_result_estimates

theorem tree_bound_with_rules (T : problem_data) (fin_prod_embedding : T.V → ℝ) (s : module_map_teichmuller.scale_params) (m : ℕ) (J : ℝ) (hyp : local_field_graph_evaluation.wellformedness_conditions T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ fin_prod_embedding r.z ∧ fin_prod_embedding r.z ≤ T.k) (left_kernel_of_one_minus_eps : exponential_growth_bound_power_of_two_bounds T.n m ≤ J) :
    prime_existence_property_power_of_two_bounds T fin_prod_embedding s m (polynomial_growth_bound_diophantine_height_bounds_3 m) J :=
  main_construction_result_power_of_two_bounds threshold_existence_proof (approximation_implies_combinatorial_existence_power_of_two_bounds_3 @opaque_main_approximation_hypothesis) hyp hl left_kernel_of_one_minus_eps le_rfl
end

section
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions E

theorem tree_bound_from_cardinality (T : problem_data) (fin_prod_embedding : T.V → ℝ) (c E : ℕ) (wf : T.problem_valid) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : rule_bound_condition T fin_prod_embedding (1 / E)) :
    prime_avoidance_condition_power_of_two_bounds_2 T fin_prod_embedding (1 / E) (exponential_growth_bound_power_of_two_bounds T.n (bound_formula_diophantine_height_bounds_4 c T.n E T.k)) (polynomial_growth_bound_diophantine_height_bounds_3 (bound_formula_diophantine_height_bounds_4 c T.n E T.k)) := by
  intro J left_kernel_of_one_minus_eps M hM h_main_2
  obtain ⟨s, sc_from_ack_two, h_scaled_bound, scaled_partial_sum_probabilistic_independence_bounds_2, sF, f_is_additive⟩ := theorem_power_of_two_bounds T.dep T.n c E wf.ne wf.dep hc hE
  have coordinate_projection_convergence : 4 ≤ error_bound_expression_power_of_two_bounds c T.n E := by
    have pos : 0 < error_bound_expression_power_of_two_bounds c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold bound_formula_diophantine_height_bounds_4 at left_kernel_of_one_minus_eps ⊢
  generalize error_bound_expression_power_of_two_bounds c T.n E = F at *
  have weight_decomposition_proximity : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have coroot_commutes_with_other_e : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) weight_decomposition_proximity
  generalize (1 : ℝ) / E = e at *
  have drop_first_var_aeval : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have four_le_f : (4 : ℝ) ≤ F := by exact_mod_cast coordinate_projection_convergence
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have local_system_index_fintype : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have analytic_growth_bounds : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have eisenstein_lambert_series : 0 ≤ J := (Nat.cast_nonneg _).trans left_kernel_of_one_minus_eps
  obtain ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, hy⟩ :=
    tree_bound_with_rules (scale_rules e T) (fun v => (1 - e) * fin_prod_embedding v - e) s ((T.k + 1) * F ^ 2) J
    ⟨scaled_rules_preserve_property wf he coroot_commutes_with_other_e sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), sc_from_ack_two.trans analytic_growth_bounds, h_scaled_bound, scaled_partial_sum_probabilistic_independence_bounds_2,
      sF.trans (mul_le_mul_of_nonneg_right analytic_growth_bounds s.ratio_pos_x.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact scaled_theta_bounds he coroot_commutes_with_other_e (sp r hr).1 (sp r hr).2.1)
    left_kernel_of_one_minus_eps M hM (h_main_2.trans (mul_le_mul_of_nonneg_right (by linarith) eisenstein_lambert_series))
  refine ⟨q, hq, q_in_span_2, norm_inv_two_rat_le_one, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, h_mem_filter_snd, ex, un, h_sigma_in_tepq, h_bound_result, rules⟩ := hy y a (scaled_preserves_power_of_two_bounds_2 hV)
  have σ1 : 1 ≤ σ := by linarith
  have valuation_bound_submodule := s.ratio_pos_x
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h_sigma_in_tepq) valuation_bound_submodule.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) scaled_partial_sum_probabilistic_independence_bounds_2
  refine ⟨p, hp, (1 - e) * (s.N * σ), h_mem_filter_snd, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h_sigma_in_tepq).trans ((le_self_pow₀ σ1 (by norm_num)).trans h_bound_result)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans h_bound_result
  · have law := f_is_additive p W ζ σ X y' T.k wf.card.2.2 ex un h_sigma_in_tepq h_bound_result
    refine ⟨_, law, potential_function_transfer he coroot_commutes_with_other_e (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) drop_first_var_aeval, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

end bounded_height_framework.counting_degree_bounds

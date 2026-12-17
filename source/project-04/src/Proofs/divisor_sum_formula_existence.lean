import Proofs.diophantine_approximation_estimates

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace finite_sum_two_plus_k_half

theorem sum_min_pow_div_eq (k : ℕ) : ∑ v : Fin (k + 2), (per_vertex_budget v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [per_vertex_budget, Fin.val_succ]
  ring

end finite_sum_two_plus_k_half

theorem main_field_existence_main_result_estimates_3 : finite_sum_two_plus_k_half := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj obtain_extra d_bound
  have ok := hs.ok
  obtain ⟨C', rfl, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework.schanuel_constants_2.sum_rational_approximation (C₀ := 10) hA le_rfl 1 (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))
  have height_product_bound_height_invariance_and_dependence := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 height_product_bound_height_invariance_and_dependence s ok
  have hw := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 bounded_height_framework.schanuel_constants_2.eventually_lambda_bound s ok
  have z_sub_x_ne_zero := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 (bounded_height_framework.schanuel_constants_2.lam_dominates_poly_in_t 8 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))
    (bounded_height_framework.schanuel_constants_2.conditional_on_K_parameters (by intro _ _; omega))) s ok
  obtain ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J s ok
  rw [pow_one] at z_sub_x_ne_zero
  have hlo : 0 ≤ lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam := by linarith [hw.lower_endpoint_bound]
  have e : (epsilon_bound_lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam : ℝ) = lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam := Real.coe_toNNReal _ hlo
  have left_kernel_of_one_minus_eps : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, h_main_bound⟩ := height_product_bound_height_invariance_and_dependence U.y₁ U.y₂ _ _ _ _ U.is_rat_d_y1 U.rat_approximation (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := epsilon_bound_lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (bounded_height_framework.schanuel_constants_2.scale_param s + 1 + (bounded_height_framework.schanuel_constants_2.scale_param s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (exists_dyadic_partition (bounded_height_framework.schanuel_constants_2.scale_param s) + 2), ∃ u, A.finite_step_range_condition u ∧ step_function_periodic_bounded u 1 R ∧
      d.D u ≤ per_vertex_budget v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (per_vertex_budget v • c • w) ≤ 2 ∧ |u.step_mean| ≤ 2 := by
    intro v
    have fatou_component : (per_vertex_budget v : ℝ) ≤ 1 := by unfold per_vertex_budget; split_ifs <;> norm_num
    obtain ⟨u, fin, digit_weight, hD, of_target, mean⟩ := (hz.smul hA (per_vertex_budget v)).quantize_step hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (bounded_height_framework.schanuel_constants_2.scale_param s + 1 + (bounded_height_framework.schanuel_constants_2.scale_param s + 1) + 1) := by positivity
        nlinarith [(per_vertex_budget v).2])
    exact ⟨u, fin, digit_weight, hD, by simpa using of_target, by simpa using mean⟩
  choose u fin digit_weight hD of_target mean using round
  have h_sieve_weight : ∀ v, (per_vertex_budget v • U.g v • c • w).step_mean = 0 := fun v => by
    rw [step_function_structure_entropy_decomposition_determinant.mass_smul, (group_action_preserves_moments _ _).2, hz.mean, mul_zero]
  have box_extension_bound : ∀ v, dist (U.g v • u v) (per_vertex_budget v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (per_vertex_budget v), _root_.dist_smul]
    exact of_target v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, norm_from_origin (c • w), ?_, fun v => ⟨(fin v).to_mv_poly_unit _,
    bounded_iff.1 ((group_action_preserves_conditions (U.g v)).2 (digit_weight v)), by rw [(group_action_preserves_moments _ _).2]; exact mean v, by rw [norm_from_origin, norm_from_origin, ← _root_.dist_smul (U.g v) (c • w) 0, smul_zero_eq_zero_indexed_family_kernel_2], box_extension_bound v,
    (proj_distance_le_distance (sub_unit_measure_eq_one A) _ (h_sieve_weight v)).1.trans (box_extension_bound v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.degree_invariant_under_torsor _ (fin v)
      _ ≤ ∑ v, (per_vertex_budget v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, finite_sum_two_plus_k_half.sum_min_pow_div_eq, e, fiber_norm_sum]
        push_cast
        ring
  · have hti : lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam * s.sc_inv_lam_pow_c 1 ≤ 1 := by
      rw [Sc.sc_inv_lam_pow_c, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.lift_single_arg.ramsey_and U.lift₂).ramsey_and h_main_bound).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [projection_commutes_with_smul_probabilistic_independence_bounds_2]
    refine symmetry_extension.scalar_mul_preserves_dist_bound (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.h_loc U.loc_y (fun E E' hE h_k_exists_2 => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [symmetry_extension.approximation_step_frobenius_approximation_convergence, transcendence_data_transcendence_height_bounds_2.map_preserves_nnneg_smul, transcendence_data_transcendence_height_bounds_2.map_preserves_addition_core_morphism_isometry_2, adelic_structure.proj_smul_x, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (shift_isometry _ _ ((𝒮 p).map_2 ((𝒮 p).T.valuation_condition_at_variable j 1 E))
      ((𝒮 p).map_2 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' h_k_exists_2]

end bounded_height_framework.E.main_result_estimates

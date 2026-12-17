import Proofs.diophantine_approximation_estimates

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace finite_sum_two_plus_k_half

theorem weight_nnratio_sum (k : ℕ) : ∑ v : Fin (k + 2), (weight_nnratio v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [weight_nnratio, Fin.val_succ]
  ring

end finite_sum_two_plus_k_half

theorem main_field_existence_main_result_estimates_3 : finite_sum_two_plus_k_half := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj obtain_extra_2 d_bound
  have ok := hs.ok
  obtain ⟨C', rfl, height_product_bound_height_invariance_and_dependence⟩ := bounded_height_framework.schanuel_constants_2.binary_sum_rational_existence (C₀ := 10) hA le_rfl 1 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  have height_product_bound_height_invariance_and_dependence := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 height_product_bound_height_invariance_and_dependence s ok
  have hw := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 bounded_height_framework.schanuel_constants_2.eventually_sieve_approximation_bounds_2 s ok
  have z_sub_x_ne_zero := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 (bounded_height_framework.schanuel_constants_2.aeval_bind1_substitution_eq 8 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))
    (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))) s ok
  obtain ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J s ok
  rw [pow_one] at z_sub_x_ne_zero
  have hlo : 0 ≤ lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam := by linarith [hw.lower_endpoint_bound]
  have e : (epsilon_bound_lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam : ℝ) = lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam := Real.coe_toNNReal _ hlo
  have left_kernel_of_one_minus_eps : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, h_main_bound_2⟩ := height_product_bound_height_invariance_and_dependence U.y₁ U.y₂ _ _ _ _ U.is_rat_d_y1 U.rat_approximation (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := epsilon_bound_lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s + 1 + (bounded_height_framework.schanuel_constants_2.trace_norm_weight s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (ceiling_of_t_to_seventh (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) + 2), ∃ u, A.finite_step_range_condition u ∧ step_function_periodic_bounded u 1 R ∧
      d.D u ≤ weight_nnratio v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (weight_nnratio v • c • w) ≤ 2 ∧ |u.step_mean| ≤ 2 := by
    intro v
    have boolean_component_weight : (weight_nnratio v : ℝ) ≤ 1 := by unfold weight_nnratio; split_ifs <;> norm_num
    obtain ⟨u, fin, eta_decay_rate, hD, Z_satisfies_relation, mean⟩ := (hz.smul hA (weight_nnratio v)).quantize_step hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s + 1 + (bounded_height_framework.schanuel_constants_2.trace_norm_weight s + 1) + 1) := by positivity
        nlinarith [(weight_nnratio v).2])
    exact ⟨u, fin, eta_decay_rate, hD, by simpa using Z_satisfies_relation, by simpa using mean⟩
  choose u fin eta_decay_rate hD Z_satisfies_relation mean using round
  have h_sieve_weight_2 : ∀ v, (weight_nnratio v • U.g v • c • w).step_mean = 0 := fun v => by
    rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, (group_action_preserves_components _ _).2, hz.mean, mul_zero]
  have box_extension_bound : ∀ v, dist (U.g v • u v) (weight_nnratio v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (weight_nnratio v), _root_.dist_smul]
    exact Z_satisfies_relation v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, p_adic_norm_formula (c • w), ?_, fun v => ⟨(fin v).map_submodule_by_linear _,
    bounded_at_one_iff.1 ((smul_preserves_truncation_and (U.g v)).2 (eta_decay_rate v)), by rw [(group_action_preserves_components _ _).2]; exact mean v, by rw [p_adic_norm_formula, p_adic_norm_formula, ← _root_.dist_smul (U.g v) (c • w) 0, smul_zero_eq_zero_indexed_family_kernel_3], box_extension_bound v,
    (proj_dist_le_dist (submodule_index_one A) _ (h_sieve_weight_2 v)).1.trans (box_extension_bound v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.degree_invariant_under_torsor _ (fin v)
      _ ≤ ∑ v, (weight_nnratio v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, finite_sum_two_plus_k_half.weight_nnratio_sum, e, graph_inl_surjective]
        push_cast
        ring
  · have hti : lo (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam * s.sc_inv_lam_pow_c 1 ≤ 1 := by
      rw [Sc.sc_inv_lam_pow_c, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.lift_single_arg.tower_le_prod U.lift₂).tower_le_prod h_main_bound_2).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [projection_commutes_with_smul_probabilistic_independence_bounds_3]
    refine symmetry_extension.distance_bound_under_group_action_sieve_approximation_bounds_2 (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.h_loc U.loc_y (fun E E' hE h_k_exists_3 => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [symmetry_extension.scaled_ker_projection, dense_embedding_data.nnonneg_smul, dense_embedding_data.additive_probabilistic_independence_bounds, matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, normed_smul_metric_space.dist_smul_nnreal, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (shift_preserves_distance_orthogonal_shift_algebra _ _ ((𝒮 p).core_morphism_map ((𝒮 p).T.apply_martingale_transform j 1 E))
      ((𝒮 p).core_morphism_map ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' h_k_exists_3]

end bounded_height_framework.E.main_result_estimates

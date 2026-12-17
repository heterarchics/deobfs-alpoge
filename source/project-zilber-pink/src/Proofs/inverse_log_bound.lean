import Proofs.diophantine_approximation_estimates

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (negated_fin_embedding scaled_ker_projection)
open bounded_height_framework.schanuel_constants_2 (OpSubgroupStructure trace_norm_weight inv_sq scaled_lambda sc_bound_coefficient)

namespace main_implication_five

theorem half_lower_bound_lo {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem fourteen_over_lo_bound {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ inverse_fifth_root t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (half_lower_bound_lo t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ inverse_fifth_root t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [inverse_fifth_root, pow_succ, div_eq_mul_inv]
    gcongr
  have g_inverse_lipschitz : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have eventually_property_c_at_top : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have bounded_height_and_index_main_implication : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end main_implication_five

open main_implication_five in
theorem main_implication_five_holds : main_implication_five := by
  intro jacobian_u_bound_exp base_structure_exists valuation_subring_triple_property K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW h_norm_bound_7 hj hQ nonvanishing_log_representation he₁ he₂ obtain_extra_2 d_bound
  obtain ⟨h, log_height_rational_bound, good⟩ := base_structure_exists U hA hW hj hQ nonvanishing_log_representation he₁ he₂ obtain_extra_2 d_bound
  obtain ⟨hT, implies_hecke_eigenvec_and_sl2_triple_3, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ trace_norm_weight s := (bounded_height_framework.schanuel_constants_2.bound_by_million le_rfl).trans hT
  have hl : trace_norm_weight s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans implies_hecke_eigenvec_and_sl2_triple_3
  have l_ne_one : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (inv_sq s) s.lam := half_lower_bound_lo (by linarith) (by linarith)
  have iterated_tower_bounds_3 : (2 : ℝ) ≤ graph_inl_surjective (trace_norm_weight s) := by exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + ceiling_of_t_to_seventh (trace_norm_weight s) / 2)
  have l_pos : (0 : ℝ) < lo (inv_sq s) s.lam := by linarith
  have h_tl_upper_bound : 1 ≤ (graph_inl_surjective (trace_norm_weight s) : ℝ) * lo (inv_sq s) s.lam := by nlinarith
  have coe : (((graph_inl_surjective (trace_norm_weight s) * epsilon_bound_lo (inv_sq s) s.lam)⁻¹ : ℝ≥0) : ℝ) = ((graph_inl_surjective (trace_norm_weight s) : ℝ) * lo (inv_sq s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, epsilon_bound_lo, Real.coe_toNNReal _ l_pos.le]
  have kernel_nonzero : graph_inl_surjective (trace_norm_weight s) * epsilon_bound_lo (inv_sq s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, epsilon_bound_lo, Real.coe_toNNReal _ l_pos.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(graph_inl_surjective (trace_norm_weight s) * epsilon_bound_lo (inv_sq s) s.lam)⁻¹ • h,
    (log_height_rational_bound.smul hA (graph_inl_surjective (trace_norm_weight s) * epsilon_bound_lo (inv_sq s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h_tl_upper_bound)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := valuation_subring_triple_property (𝒮 p) (Q : ℤ) (jacobian_u_bound_exp hW p) (h_norm_bound_7 p) hj (U.equiv_extension_preserves_injectivity p)
    have valuation_subring_integral : graph_inl_surjective (trace_norm_weight s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at iterated_tower_bounds_3
      linarith
    set Z := one_point_weighted_sum_probabilistic_independence_bounds p.1 (negated_fin_embedding (ceiling_of_t_to_seventh (trace_norm_weight s) + 2)) (fun v => weight_nnratio v • U.x p v) Q
    set b := (𝒮 p).T.apply_martingale_transform j 1 (height_inv_real_le_two (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : graph_inl_surjective (trace_norm_weight s) • row_update_single (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = (graph_inl_surjective (trace_norm_weight s) * epsilon_bound_lo (inv_sq s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).core_morphism_map b = (graph_inl_surjective (trace_norm_weight s) * epsilon_bound_lo (inv_sq s) s.lam)⁻¹ • (𝒮 p).core_morphism_map ((graph_inl_surjective (trace_norm_weight s) * epsilon_bound_lo (inv_sq s) s.lam) • b) := by
      rw [dense_embedding_data.nnonneg_smul, smul_smul, inv_mul_cancel₀ kernel_nonzero, one_smul]
    have d2 : dist ((𝒮 p).core_morphism_map Z) ((𝒮 p).core_morphism_map ((graph_inl_surjective (trace_norm_weight s) * epsilon_bound_lo (inv_sq s) s.lam) • b)) ≤
        graph_inl_surjective (trace_norm_weight s) * (3 * lo (inv_sq s) s.lam * (inverse_fifth_root (trace_norm_weight s) + (trace_norm_weight s)⁻¹ ^ 8)) := by
      rw [← e0, dense_embedding_data.embedding_is_isometry]
      calc dist Z _ = dist (graph_inl_surjective (trace_norm_weight s) • (graph_inl_surjective (trace_norm_weight s))⁻¹ • Z) (graph_inl_surjective (trace_norm_weight s) • row_update_single (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ valuation_subring_integral, one_smul]
        _ = graph_inl_surjective (trace_norm_weight s) * dist ((graph_inl_surjective (trace_norm_weight s))⁻¹ • Z) (row_update_single (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := normed_smul_metric_space.dist_smul_nnreal _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := fourteen_over_lo_bound ht hl
    have inv_log_sq_bound : inv_sq s = (trace_norm_weight s)⁻¹ ^ 2 := rfl
    rw [← inv_log_sq_bound] at key
    rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, e1, normed_smul_metric_space.dist_smul_nnreal, coe]
    have three_way_shifted_sum := dist_triangle (A.field_map p.1 h) ((𝒮 p).core_morphism_map Z) ((𝒮 p).core_morphism_map ((graph_inl_surjective (trace_norm_weight s) * epsilon_bound_lo (inv_sq s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have one_minus_s_sq : 14 = lo (inv_sq s) s.lam * (14 / lo (inv_sq s) s.lam) := by field_simp
    have h_t_pos_2 : (0 : ℝ) < graph_inl_surjective (trace_norm_weight s) := by linarith
    have hsum : dist (A.field_map p.1 h) ((𝒮 p).core_morphism_map Z) + graph_inl_surjective (trace_norm_weight s) * (3 * lo (inv_sq s) s.lam * (inverse_fifth_root (trace_norm_weight s) + (trace_norm_weight s)⁻¹ ^ 8)) ≤
        (graph_inl_surjective (trace_norm_weight s) : ℝ) * lo (inv_sq s) s.lam * (ε₁ + ε₂ + 7 / 2 * inverse_fifth_root (trace_norm_weight s)) := by
      have hp' : dist (A.field_map p.1 h) ((𝒮 p).core_morphism_map Z) ≤ graph_inl_surjective (trace_norm_weight s) * (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [one_minus_s_sq] at hp'
      have : (graph_inl_surjective (trace_norm_weight s) : ℝ) * lo (inv_sq s) s.lam * (14 / lo (inv_sq s) s.lam + 3 * (trace_norm_weight s)⁻¹ ^ 8) ≤
          (graph_inl_surjective (trace_norm_weight s) : ℝ) * lo (inv_sq s) s.lam * (inverse_fifth_root (trace_norm_weight s) / 2) := by gcongr
      nlinarith
    linarith

end bounded_height_framework.E.main_result_estimates

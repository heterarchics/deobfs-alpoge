import Proofs.diophantine_approximation_estimates

open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (pair_index_to_nat approximation_step_frobenius_approximation_convergence)
open bounded_height_framework_2.schanuel_constants_2 (growth_parameters tower_monotonicity_hilbert_irreducibility_nullstellensatz inv_sq scaled_lambda ratio_mod_p)

namespace main_implication_five

theorem lo_lower_bound {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem fourteen_over_lo_bound {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ inverse_fifth_root t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (lo_lower_bound t1 ((pow_nonneg t0.le 20).trans hl))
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
  have phi_preserves_sum_condition : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have bounded_rational_projection_from_linear_map : 62 * t⁻¹ ^ 2 ≤ 1 := by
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
  intro lemma_nat_inequality def_X valuation_subring_triple_property K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW h_norm_bound_6 hj hQ nonvanishing_log_representation he₁ he₂ obtain_extra d_bound
  obtain ⟨h, log_height_rational_bound, good⟩ := def_X U hA hW hj hQ nonvanishing_log_representation he₁ he₂ obtain_extra d_bound
  obtain ⟨hT, implies_hecke_eigenvec_and_sl2_triple_3, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ tower_monotonicity_hilbert_irreducibility_nullstellensatz s := (bounded_height_framework_2.schanuel_constants_2.bound_by_million le_rfl).trans hT
  have hl : tower_monotonicity_hilbert_irreducibility_nullstellensatz s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans implies_hecke_eigenvec_and_sl2_triple_3
  have l_ne_one : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (inv_sq s) s.lam := lo_lower_bound (by linarith) (by linarith)
  have iterated_tower_bounds_3 : (2 : ℝ) ≤ divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + exists_dyadic_partition (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) / 2)
  have l_pos : (0 : ℝ) < lo (inv_sq s) s.lam := by linarith
  have h_tl_upper_bound : 1 ≤ (divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) : ℝ) * lo (inv_sq s) s.lam := by nlinarith
  have coe : (((divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * epsilon_bound_lo (inv_sq s) s.lam)⁻¹ : ℝ≥0) : ℝ) = ((divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) : ℝ) * lo (inv_sq s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, epsilon_bound_lo, Real.coe_toNNReal _ l_pos.le]
  have kernel_nonzero : divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * epsilon_bound_lo (inv_sq s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, epsilon_bound_lo, Real.coe_toNNReal _ l_pos.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * epsilon_bound_lo (inv_sq s) s.lam)⁻¹ • h,
    (log_height_rational_bound.smul hA (divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * epsilon_bound_lo (inv_sq s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h_tl_upper_bound)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := valuation_subring_triple_property (𝒮 p) (Q : ℤ) (lemma_nat_inequality hW p) (h_norm_bound_6 p) hj (U.bool_generator p)
    have valuation_subring_integral : divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at iterated_tower_bounds_3
      linarith
    set Z := morphism_evaluation_at_points p.1 (pair_index_to_nat (exists_dyadic_partition (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + 2)) (fun v => weight_nnratio v • U.x p v) Q
    set b := (𝒮 p).T.galois_module_structure_galois_lattice_decomposition j 1 (linear_form_shift (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) • span_single (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = (divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * epsilon_bound_lo (inv_sq s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).map_2 b = (divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * epsilon_bound_lo (inv_sq s) s.lam)⁻¹ • (𝒮 p).map_2 ((divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * epsilon_bound_lo (inv_sq s) s.lam) • b) := by
      rw [dense_embedding_data.map_preserves_nnneg_smul, smul_smul, inv_mul_cancel₀ kernel_nonzero, one_smul]
    have d2 : dist ((𝒮 p).map_2 Z) ((𝒮 p).map_2 ((divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * epsilon_bound_lo (inv_sq s) s.lam) • b)) ≤
        divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * (3 * lo (inv_sq s) s.lam * (inverse_fifth_root (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ 8)) := by
      rw [← e0, dense_embedding_data.map_preserves_distance_core_morphism_isometry_2]
      calc dist Z _ = dist (divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) • (divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s))⁻¹ • Z) (divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) • span_single (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ valuation_subring_integral, one_smul]
        _ = divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * dist ((divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s))⁻¹ • Z) (span_single (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := fourteen_over_lo_bound ht hl
    have inv_log_sq_bound : inv_sq s = (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ 2 := rfl
    rw [← inv_log_sq_bound] at key
    rw [adelic_structure.proj_smul_x, e1, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, coe]
    have triangular_map := dist_triangle (A.fiber_map_x p.1 h) ((𝒮 p).map_2 Z) ((𝒮 p).map_2 ((divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * epsilon_bound_lo (inv_sq s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have one_minus_s_sq : 14 = lo (inv_sq s) s.lam * (14 / lo (inv_sq s) s.lam) := by field_simp
    have h_t_pos_2 : (0 : ℝ) < divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) := by linarith
    have hsum : dist (A.fiber_map_x p.1 h) ((𝒮 p).map_2 Z) + divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * (3 * lo (inv_sq s) s.lam * (inverse_fifth_root (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) + (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ 8)) ≤
        (divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) : ℝ) * lo (inv_sq s) s.lam * (ε₁ + ε₂ + 7 / 2 * inverse_fifth_root (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)) := by
      have hp' : dist (A.fiber_map_x p.1 h) ((𝒮 p).map_2 Z) ≤ divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) * (lo (inv_sq s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [one_minus_s_sq] at hp'
      have : (divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) : ℝ) * lo (inv_sq s) s.lam * (14 / lo (inv_sq s) s.lam + 3 * (tower_monotonicity_hilbert_irreducibility_nullstellensatz s)⁻¹ ^ 8) ≤
          (divisor_total_space (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) : ℝ) * lo (inv_sq s) s.lam * (inverse_fifth_root (tower_monotonicity_hilbert_irreducibility_nullstellensatz s) / 2) := by gcongr
      nlinarith
    linarith

end bounded_height_framework_2.E.main_result_estimates

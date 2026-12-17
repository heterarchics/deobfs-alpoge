import Proofs.matrix_mixing_variance

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open bounded_height_framework.schanuel_constants_2 (OpSubgroupStructure trace_norm_weight inv_sq scaled_lambda)

private theorem zero_index_eq_G {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {η l : ℝ}
    (L : iterative_sequence_structure D η l) (j : ℕ) : approximation_bound_with_error L 0 j = L.G j := by
  cases j <;> rfl

private theorem nonneg_on_zero_three {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 3) : 0 ≤ log_ratio_expr η :=
  Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

theorem diagonal_level_rational_solution (h_base_point : base_point_existence_lattice_approximation_construction_3) (h_param_constraints_5 : parameter_constraints_lattice_approximation_construction) (bounded_antitone_word_2 : bounded_antitone_word) :
    diagonal_level_solution := by
  intro K A d C n a s _ _ _ 𝒮 T hA adm j hj round V nilpotent_vector_in_span hV
  have hs : bounded_height_framework.schanuel_constants_2.good_state_structure s := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 bounded_height_framework.schanuel_constants_2.good_state_ae s adm.ok
  obtain ⟨witness_6, h_unit, -, unit, h_unit_component, obtain_component_6, -, -⟩ := h_param_constraints_5 adm
  obtain ⟨y, eqv, Z_satisfies_relation, lifts⟩ := round
  have ht := hs.t
  have hl := hs.lam
  have left_kernel_of_one_minus_eps := hs.J
  have h_mem_cast := hs.lam_eq
  have hbase : 1 ≤ s.lift_to_extended_index n 10 := Nat.ceil_pos.2 (pow_pos (by nlinarith) _)
  obtain ⟨u, hu, lift⟩ := lifts V nilpotent_vector_in_span fun ω => (hV ω).trans (by
    exact_mod_cast chain_of_boxes.counting_function_monotone_in_k hbase (by unfold ex; omega))
  have h_scaled_var_ge_one_2 : (1 : ℝ) ≤ scaled_variance_param n a s := by exact_mod_cast witness_6
  have hΘ : 1 ≤ power_param a s := by linarith
  have hε0 : 0 < unit_sum_mod_p n a s := hs.w_pos _
  have hinv : (trace_norm_weight s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have epsilon_minus_one_mem : unit_sum_mod_p n a s ≤ 1 := pow_le_one₀ (by positivity) hinv
  have hsq : unit_sum_mod_p n a s ≤ √(trace_norm_weight s * unit_sum_mod_p n a s) := Real.le_sqrt_of_sq_le (by nlinarith)
  have defect_pow_le : power_param a s ^ j ≤ power_param a s ^ n := pow_le_pow_right₀ hΘ hj
  have h_log_height_nonneg_3 : 0 ≤ power_param a s ^ j * √(trace_norm_weight s * unit_sum_mod_p n a s) := by positivity
  have defect_bound_3 : power_param a s ^ j * √(trace_norm_weight s * unit_sum_mod_p n a s) * power_param a s ≤ 1 := by
    rw [← unit, pow_succ]
    have := mul_le_mul_of_nonneg_right defect_pow_le (Real.sqrt_nonneg (trace_norm_weight s * unit_sum_mod_p n a s))
    nlinarith
  have h_e_eq_zero : 0 < scaled_lambda s a := hs.w_pos a
  have fourier_parity : scaled_lambda s a ≤ 1 := pow_le_one₀ (by positivity) hinv
  have jacobian_nondegenerate : trace_norm_weight s ^ a * scaled_lambda s a = 1 := by
    rw [bounded_height_framework.schanuel_constants_2.scaled_lambda, ← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  have hId : power_param a s * scaled_lambda s a ^ 2 = trace_norm_weight s ^ 2 := by
    calc power_param a s * scaled_lambda s a ^ 2 = trace_norm_weight s ^ 2 * (trace_norm_weight s ^ a * scaled_lambda s a) ^ 2 := by rw [power_param]; ring
      _ = trace_norm_weight s ^ 2 := by rw [jacobian_nondegenerate]; ring
  have hXE : power_param a s ^ j * √(trace_norm_weight s * unit_sum_mod_p n a s) * 10000 ≤ scaled_lambda s a ^ 2 := by
    have : power_param a s ^ j * √(trace_norm_weight s * unit_sum_mod_p n a s) * trace_norm_weight s ^ 2 ≤ scaled_lambda s a ^ 2 := by
      rw [← hId]; nlinarith
    nlinarith
  have epsilon_in_span : power_param a s ^ j * unit_sum_mod_p n a s ≤ power_param a s ^ j * √(trace_norm_weight s * unit_sum_mod_p n a s) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have implies_hecke_eigenvec_and_sl2_triple_3 : a + 1 ≤ K.al := by
    have := adm.exponent
    have := Nat.le_mul_of_pos_right (12 * a + 12) (show 0 < n + 1 by omega)
    omega
  have h_applied_3 : 100 ≤ scaled_lambda s a * s.lam := by
    have := adm.ok.t_pow_a_le_lam implies_hecke_eigenvec_and_sl2_triple_3
    rw [pow_succ] at this
    nlinarith
  have defect_term_le_lam : power_param a s ^ j ≤ s.lam := by
    rw [power_param, ← pow_mul]
    refine adm.ok.t_pow_a_le_lam ?_
    have := adm.exponent
    have := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega) (show j ≤ n + 1 by omega)
    omega
  have key : ∀ p : product_dimension_structure 10 s.J, (approx_pair_shift_probabilistic_independence_bounds_2 (power_param a s ^ j * √(trace_norm_weight s * unit_sum_mod_p n a s) * s.lam) (fun E => s.lam_eq • (T.low p).G j E) (y p) ∧
      (approx_pair_shift_probabilistic_independence_bounds_2 (power_param a s ^ j * √(trace_norm_weight s * unit_sum_mod_p n a s) * s.lam) (y p) fun E => s.lam_eq • approximation_bound_with_error (T.high p) (j - j) j E) ∧
      ∀ E, proper_analytic_action_data E → p_adic_norm_formula (proj_onto_set (y p E)) ≤ 2 * (power_param a s ^ j * unit_sum_mod_p n a s * s.lam)) →
      ∀ E, proper_analytic_action_data E → dist (y p E) (s.lam_eq • (T.low p).G j E) ≤ 3 / 5 * scaled_lambda s a * s.lam := by
    rintro p ⟨lo, up, nu⟩ E hE
    rw [Nat.sub_self, zero_index_eq_G] at up
    have h_nonneg_26 : 0 ≤ inv_sq s := by unfold inv_sq; positivity
    have h_pow_le_one_6 : inv_sq s ≤ 1 := pow_le_one₀ (by positivity) hinv
    have h_frac_simplify : (2 : ℝ) / scaled_variance_param n a s ≤ 2 := div_le_self (by norm_num) h_scaled_var_ge_one_2
    have bound_monotone_exponent : 0 ≤ log_ratio_expr (offset_param n a s) :=
      nonneg_on_zero_three (add_nonneg h_nonneg_26 (by positivity)) (show inv_sq s + 2 / scaled_variance_param n a s ≤ 3 by linarith)
    have hn : (n : ℝ) + 1 ≤ trace_norm_weight s := (bounded_height_framework.schanuel_constants_2.n_plus_one_le_T n).trans adm.ok.1
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have h_j_times_bound_2 : (j : ℝ) * inv_sq s ≤ 1 :=
      calc (j : ℝ) * inv_sq s ≤ trace_norm_weight s * (trace_norm_weight s)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) h_nonneg_26
        _ = (trace_norm_weight s)⁻¹ := by field_simp
        _ ≤ 1 := hinv
    have swap_flag := bounded_antitone_word_2 (T.high p) (T.low p) (h_base_point adm p).2.2.1 (h_base_point adm p).2.1
      ((mul_le_mul_of_nonneg_right hj' bound_monotone_exponent).trans obtain_component_6)
      ((mul_le_mul_of_nonneg_left hs.le_good_regime_parameter_bounds (Nat.cast_nonneg j)).trans h_j_times_bound_2) (eqv p) lo up nu E hE
    have hdiff : (j : ℝ) * (log_ratio_expr (offset_param n a s) - log_ratio_expr (inv_sq s)) ≤ scaled_lambda s a ^ 2 / 4 := by
      rcases le_total 0 (log_ratio_expr (offset_param n a s) - log_ratio_expr (inv_sq s)) with h | h
      · exact (mul_le_mul_of_nonneg_right hj' h).trans h_unit_component
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) h]
    obtain ⟨D, hD⟩ : ∃ D, D = dist (y p E) (s.lam_eq • (T.low p).G j E) := ⟨_, rfl⟩
    rw [← hD] at swap_flag ⊢
    rw [h_mem_cast] at swap_flag
    set X := power_param a s ^ j * √(trace_norm_weight s * unit_sum_mod_p n a s)
    have h_last_bound_4 : 0 ≤ s.lam := by linarith [sq_nonneg (trace_norm_weight s)]
    have hν : X * s.lam + 2 * (power_param a s ^ j * unit_sum_mod_p n a s * s.lam) ≤ 3 * X * s.lam := by
      linarith [mul_le_mul_of_nonneg_right epsilon_in_span h_last_bound_4]
    have hX1 : X ≤ 1 := by linarith [pow_le_one₀ (n := 2) h_e_eq_zero.le fourier_parity]
    have h₂ : (X * s.lam + 2 * (power_param a s ^ j * unit_sum_mod_p n a s * s.lam)) *
        (4 * s.lam + (X * s.lam + 2 * (power_param a s ^ j * unit_sum_mod_p n a s * s.lam))) ≤
        3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) :=
      mul_le_mul hν (by linarith) (by positivity) (by positivity)
    have h₃ : 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) ≤ s.lam ^ 2 * (21 / 10000 * scaled_lambda s a ^ 2) :=
      calc 3 * X * s.lam * (4 * s.lam + 3 * X * s.lam) = s.lam ^ 2 * (12 * X + 9 * X ^ 2) := by ring
        _ ≤ s.lam ^ 2 * (21 * X) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hX1 h_log_height_nonneg_3]) (sq_nonneg _)
        _ ≤ s.lam ^ 2 * (21 / 10000 * scaled_lambda s a ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h₄ := mul_le_mul_of_nonneg_left hdiff (sq_nonneg s.lam)
    have : D ^ 2 ≤ (3 / 5 * scaled_lambda s a * s.lam) ^ 2 :=
      calc _ ≤ s.lam ^ 2 * (scaled_lambda s a ^ 2 / 4) + s.lam ^ 2 * (21 / 10000 * scaled_lambda s a ^ 2) := by linarith
        _ ≤ (3 / 5 * scaled_lambda s a * s.lam) ^ 2 := by linarith [sq_nonneg (scaled_lambda s a * s.lam)]
    exact (pow_le_pow_iff_left₀ (hD ▸ dist_nonneg) (by positivity) two_ne_zero).1 this
  have h_last_bound_4 : 0 < s.lam := by linarith [mul_pos (by linarith : (0 : ℝ) < trace_norm_weight s) (by linarith : (0 : ℝ) < trace_norm_weight s)]
  have h_lambda_nonneg : s.lam_eq ≠ 0 := fun e => by rw [e, NNReal.coe_zero] at h_mem_cast; linarith
  have lift_single_arg : bounded_height_framework.schanuel_constants_2.reduction_compatibility_descent_data_morphisms_pole_submodules 𝒮 (9 * power_param a s ^ j * unit_sum_mod_p n a s + 9 * power_param a s ^ j * unit_sum_mod_p n a s)
      (power_param a s ^ j * unit_sum_mod_p n a s + 3 / 5 * scaled_lambda s a) (s.lam_eq⁻¹ • u) (fun p => (𝒮 p).T.G j) V := by
    refine weight_exception_sum_bound.mono (weight_exception_sum_bound.tower_le_prod lift Z_satisfies_relation) le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have h₁ := key p hp₂ _ (lift_reduction_interpolation.zmod_reduction_preserves_property hj hE.1)
    rw [← (𝒮 p).embedding_is_isometry, dense_embedding_data.nnonneg_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add (hp₁ E hE) h₁)
    have h₃ := normed_smul_metric_space.dist_smul_nnreal s.lam_eq (A.field_map p.1 (s.lam_eq⁻¹ • u)) ((𝒮 p).core_morphism_map ((𝒮 p).T.G j E))
    rw [matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, smul_smul, mul_inv_cancel₀ h_lambda_nonneg, one_smul, h_mem_cast, ← matroid_structure_entropy_decomposition_determinant_3.proj_smul_x, T.link p j] at h₃
    show dist _ ((𝒮 p).core_morphism_map ((𝒮 p).T.G j E)) ≤ _
    rw [T.link p j]
    exact le_of_mul_le_mul_left (h₃.ge.trans (h₂.trans_eq (by ring))) h_last_bound_4
  have implies_euclidean_plane : scaled_lambda s a ^ 2 ≤ scaled_lambda s a := pow_le_of_le_one h_e_eq_zero.le fourier_parity two_ne_zero
  have e_lower_bound : 100 * scaled_lambda s a ≤ 1 := hs.f_pos_le_one adm.accuracy
  obtain ⟨G, hG, modular_linear_combination⟩ := bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 (bounded_height_framework.schanuel_constants_2.rational_approximation_step_probabilistic_independence_bounds_5 (n := n) hA (le_refl 10) 1
    (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))) s adm.ok 𝒮 _ _ _ _ _ _ V (fun p E hE =>
      ⟨((𝒮 p).T.norm_moment_bound _ hj E hE).2, bounded_height_framework.schanuel_constants_2.eventually_iff_forall_good.1 (bounded_height_framework.schanuel_constants_2.eventually_bound_on_G n) s adm.ok (𝒮 p).T j hj E hE,
        (((𝒮 p).T.G_satisfies_property _ hj).valid_implies_well_formed E hE).step_mean⟩) nilpotent_vector_in_span (by linarith) (by linarith) (hu.smul hA s.lam_eq⁻¹) lift_single_arg
  have hti : s.sc_inv_lam_pow_c 1 * (scaled_lambda s a * s.lam) = scaled_lambda s a := by
    rw [show s.sc_inv_lam_pow_c 1 * (scaled_lambda s a * s.lam) = scaled_lambda s a * (s.lam * s.sc_inv_lam_pow_c 1) by ring, hs.lam_times_g_one_eq_one, mul_one]
  have h_inv_bound_4 := mul_le_mul_of_nonneg_left h_applied_3 (hs.sc_inv_lam_pow_positive_good_regime_parameter_bounds_3 1).le
  refine ⟨G, hG.mono le_rfl ?_, modular_linear_combination.mono (by linarith) (by linarith)⟩
  rw [NNReal.coe_inv, h_mem_cast]
  calc s.lam⁻¹ * (3 * power_param a s ^ j * s.lam ^ 255) ≤ s.lam⁻¹ * (3 * s.lam * s.lam ^ 255) := by gcongr
    _ = 3 * s.lam ^ 255 := by field_simp
    _ ≤ s.lam * s.lam ^ 255 := by gcongr; linarith [hs.tower_one_lower_bound]
    _ = s.lam ^ 256 := by ring
end bounded_height_framework.E.lattice_approximation_construction

import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data
open bounded_height_framework_2.E (integer_valued_function realizes_L exists_nonvanishing_homogeneous transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework_2.E.ultrafilter_limit_structure_reduction_valuation_roth (primrec_fst_of_tuple flow_update separates_points_by_algebra_maps)

namespace auxiliary_bounds_derived_inequalities
variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}

private theorem rho_at_least_two (h : L.lifting_hypotheses) : 2 ≤ L.ρ := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.U_at_least_100.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_sub_ne_zero : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  exact_mod_cast h_sub_ne_zero.trans hρ

private theorem epsilon_over_ten_bound (h : L.lifting_hypotheses) : 2 ≤ L.ε / 10 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.U_at_least_100.1
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  have linear_bound_sq : (20 : ℝ) ≤ (L.U : ℝ) ^ 25 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have key : 20 * (L.U : ℝ) ^ 5 ≤ L.S.lam := by
    calc 20 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 := by gcongr
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := hl
  rw [auxiliary_structure_sieve_bilinear_intersection_axioms.ε, div_div, le_div_iff₀ (by positivity)]
  linarith

private theorem g_over_rho_minus_one_bound (h : L.lifting_hypotheses) {G : ℝ} (hG : G ≤ n * L.S.κ * (L.U : ℝ) ^ 2) :
    2 * G / ((L.ρ - 1 : ℕ) : ℝ) ≤ L.ε / 100 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h.U_at_least_100.1
  have hn : (n : ℝ) ≤ L.U / 10 := by
    have : ((10 * n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast h.U_at_least_100.2.2
    push_cast at this
    linarith
  have hκ : L.S.κ ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 := h.lam.2.2
  have hl : (L.U : ℝ) ^ 30 ≤ L.S.lam := h.lam.1
  have h_lam_pos : (0 : ℝ) < L.S.lam := lt_of_lt_of_le (by positivity) hl
  have two := rho_at_least_two h
  have hc : ((L.ρ - 1 : ℕ) : ℝ) = (L.ρ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ : (L.U : ℝ) ^ 9 * L.S.lam ≤ L.ρ := Nat.le_ceil _
  have h_sub_ne_zero : (2 : ℝ) ≤ (L.U : ℝ) ^ 9 * L.S.lam := by
    have a : (1 : ℝ) ≤ (L.U : ℝ) ^ 9 := one_le_pow₀ (by linarith)
    have b : (2 : ℝ) ≤ (L.U : ℝ) ^ 30 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have cpos : (0 : ℝ) < ((L.ρ - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ L.ρ := by exact_mod_cast two
    rw [hc]; linarith
  have continuity_of_L_on_real_domain : (L.U : ℝ) ^ 9 * L.S.lam / 2 ≤ ((L.ρ - 1 : ℕ) : ℝ) := by rw [hc]; linarith
  have h_snd_bound : (0 : ℝ) < (L.U : ℝ) ^ 5 := by positivity
  rw [div_le_iff₀ cpos]
  calc 2 * G ≤ 2 * ((L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) * (L.U : ℝ) ^ 2) := by
        have := L.S.kappa_nonneg
        have : (n : ℝ) * L.S.κ ≤ (L.U / 10) * (2 / 5 * (L.S.lam : ℝ) ^ 2) :=
          mul_le_mul hn hκ this (by positivity)
        nlinarith [sq_nonneg (L.U : ℝ)]
    _ = 2 / 25 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 3 := by ring
    _ ≤ (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 4 / 200 := by
        have : 2 / 25 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 4 / 200 := by
          have : 0 ≤ (L.U : ℝ) ^ 3 := by positivity
          nlinarith
        nlinarith [sq_nonneg (L.S.lam : ℝ)]
    _ = L.ε / 100 * ((L.U : ℝ) ^ 9 * L.S.lam / 2) := by
        rw [auxiliary_structure_sieve_bilinear_intersection_axioms.ε]; field_simp; ring
    _ ≤ L.ε / 100 * ((L.ρ - 1 : ℕ) : ℝ) := by
        have : 0 ≤ L.ε / 100 := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.ε]; positivity
        gcongr
end auxiliary_bounds_derived_inequalities

open auxiliary_bounds_derived_inequalities in
theorem main_implication_chain_result_main_estimates_and_descent_2 : implication_chain_to_sieve_bilinear_intersection_axioms_5 := by
  intro h_intro_133 h_weight_bound_8 h_approx_update bilinear_axioms A n L h 𝒜 σ _ _ _ _ 𝒜' _ _ Z Z' φ w w' a y g k D e m hk fin_rank_congruence hD
    rep fg_implies_finite_span loc off shift_matrix_factorization card sum
  set c : ℝ≥0 := ((L.ρ - 1 : ℕ) : ℝ≥0) with h_c_def_4
  have two := rho_at_least_two h
  have cpos : 0 < c := by rw [h_c_def_4]; exact_mod_cast (by omega : 0 < L.ρ - 1)
  have f1 : A.finite_step_range_condition (k⁻¹ • y) := fin_rank_congruence.smul k⁻¹
  obtain ⟨y₃, f₃, h_obtain_triple, D₃, d₃⟩ :=
    A.approximate_scalar_multiple_existence (f1.is_unit_dilation c) (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support (k⁻¹ • y) c) 1
  have approximation_step_frobenius_approximation_convergence : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y₃ L.ρ := by
    have e1 : ⌈((1 : ℝ≥0) : ℝ) * (c : ℝ)⌉₊ + 1 = L.ρ := by
      rw [NNReal.coe_one, one_mul, h_c_def_4, NNReal.coe_natCast, Nat.ceil_natCast]
      omega
    rwa [e1] at h_obtain_triple
  have hD1 : A.D (k⁻¹ • y) ≤ D := by
    have e1 := A.D_smul_scaling k⁻¹ 0 y
    rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at e1
    rw [e1, NNReal.coe_inv]
    calc (k : ℝ)⁻¹ * A.D y ≤ (k : ℝ)⁻¹ * (k * D) := by gcongr
      _ = D := by field_simp
  refine ⟨g • y₃, ⟨f₃.sigma_fst_is_type_fn g, asymptotic_bounds_and_scaling.group_action_preserves_predicate approximation_step_frobenius_approximation_convergence g, ?_⟩, ?_⟩
  · change A.D (A.toadmissible_structure_entropy_decomposition_determinant.sigma_fst_is_type_fn g y₃) ≤ D
    rw [A.degree_invariant_under_torsor g f₃]
    calc A.D y₃ ≤ (1 : ℝ≥0) * A.D ((k⁻¹ • y).is_unit_dilation c) := D₃
      _ ≤ A.D (k⁻¹ • y) := by rw [NNReal.coe_one, one_mul]; exact A.distance_nonnegative_scaling_bound f1 c
      _ ≤ D := hD1
  refine (h_intro_133 L.S).mono rep le_rfl fun P hP hR => ?_
  have hπ : 0 < L.π := h.normalized_squared_norm.1
  have hπ' : L.π ≤ 1 / 1000 := h.normalized_squared_norm.2.1
  have m1 := (bilinear_axioms L.S P Z w (k • a) y (k * e) (90 * L.π) hP hR).smul k⁻¹
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul] at m1
  have eval2_hom_from_base : ((k⁻¹ : ℝ≥0) : ℝ) * (k * e) = e := by
    rw [NNReal.coe_inv]; field_simp
  rw [eval2_hom_from_base] at m1
  have real_inequality_convexity : L.S.ratfunc_eval_and_deriv_pair P Z w a y₃ (e + L.ε / 100 + 2) (90 * L.π) := by
    refine ⟨m1.1, fun E hE => ?_⟩
    have pl := h_approx_update L.S P w E hP m1.1 hE.1
    have existence_bound_constant : 0 ≤ gt_implies_trivial_gt L.S a 0 := Real.sqrt_nonneg _
    have h_kernel_dist_bound : gt_implies_trivial_gt L.S a 0 ^ 2 ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by
      have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
      have det_invariant_under_unimodular_left_mult : 0 ≤ (n : ℝ) * L.S.κ := mul_nonneg n.cast_nonneg L.S.kappa_nonneg
      calc gt_implies_trivial_gt L.S a 0 ^ 2 ≤ (√(n * L.S.κ) * ∑ x, (a x : ℝ)) ^ 2 :=
            pow_le_pow_left₀ existence_bound_constant (h_weight_bound_8 L.S a 0).2.1 2
        _ = n * L.S.κ * (∑ x, (a x : ℝ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt det_invariant_under_unimodular_left_mult]
        _ ≤ n * L.S.κ * (L.U : ℝ) ^ 2 := by gcongr
    have dilation_close : dist ((L.S.scaled_y0 w a P E).is_unit_dilation c) (L.S.scaled_y0 w a P E) ≤ L.ε / 100 := by
      refine (pl.clip a c cpos).trans ?_
      have := g_over_rho_minus_one_bound h h_kernel_dist_bound
      rwa [h_c_def_4, NNReal.coe_natCast]
    have d1 : dist (A.fiber_map_x P y₃) (A.fiber_map_x P ((k⁻¹ • y).is_unit_dilation c)) ≤ 2 := by
      refine ((A.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      simpa only [one_smul] using d₃
    have d2 : dist (A.fiber_map_x P ((k⁻¹ • y).is_unit_dilation c)) ((L.S.scaled_y0 w a P E).is_unit_dilation c) ≤ e := by
      rw [A.proj_dilation]
      refine ((step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz c).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact m1.2 E hE
    linarith [dist_triangle (A.fiber_map_x P y₃) (A.fiber_map_x P ((k⁻¹ • y).is_unit_dilation c)) (L.S.scaled_y0 w a P E),
      dist_triangle (A.fiber_map_x P ((k⁻¹ • y).is_unit_dilation c)) ((L.S.scaled_y0 w a P E).is_unit_dilation c) (L.S.scaled_y0 w a P E)]
  have zmod4_eval_ring_hom := (bilinear_axioms L.S P Z w a y₃ _ _ hP real_inequality_convexity).of_target y₃ _ L.π (by rw [dist_self, zero_add])
    (by linarith)
  obtain ⟨E, hE⟩ := fg_implies_finite_span P hP
  have etale_lifting_2 := (bilinear_axioms L.S P Z w a y₃ _ _ hP zmod4_eval_ring_hom).reset Z' φ w' g L.π (100 * L.π) loc ⟨E, hE⟩ off
    shift_matrix_factorization (by linarith)
  have h_mutual_info_nonneg : 0 ≤ L.S.entropy_bound_expression (L.π + L.π + 100 * L.π) := by
    unfold algebraic_cocycle_data.entropy_bound_expression; positivity
  have h_norm_bound_37 := h.normalized_squared_norm.2.2.2.2.2 (L.π + L.π + 100 * L.π) (by linarith) (by linarith)
  have frobenius_convergence : (Fintype.card 𝒜' : ℝ) ≤ L.N := by exact_mod_cast card
  have step : (∑ x, (a x : ℝ)) * Fintype.card 𝒜' * L.S.entropy_bound_expression (L.π + L.π + 100 * L.π) ≤
      L.U * L.N * L.S.entropy_bound_expression (L.π + L.π + 100 * L.π) := by
    have s0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun _ _ => (a _).coe_nonneg
    gcongr
  have e2 := epsilon_over_ten_bound h
  refine (bilinear_axioms L.S P Z' w' a (g • y₃) _ _ hP etale_lifting_2).of_target (g • y₃) (e + L.ε / 2) _
    (by rw [dist_self, zero_add]; linarith) le_rfl

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions

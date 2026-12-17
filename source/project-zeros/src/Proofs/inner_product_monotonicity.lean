module

public import Proofs.sieve_weighted_measure
public import Proofs.rational_approximation_projection
public import Proofs.additive_comb_sieve
public import Proofs.weighted_integral_cone
public import Proofs.rational_approx_predicate
public import Proofs.perturbed_sum_distance
public import Proofs.shift_discrepancy_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve)

theorem monotonicity_under_prime_map (P : Nat.Primes) (a b : w.A.M.F) :
    inner_product_form a b ≤ inner_product_form (w.A.field_map P a) (w.A.field_map P b) := by
  have h1 := dist_sq_expansion_normed_cone_structure a b
  have h2 := dist_sq_expansion_normed_cone_structure (w.A.field_map P a) (w.A.field_map P b)
  rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at h2
  have h3 := w.dist_nonexpanding_under P a b
  have h4 := dist_nonneg (x := w.A.field_map P a) (y := w.A.field_map P b)
  nlinarith

theorem monotone_in_parameters_zeta_approximation_and_discrepancy (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ξ η : ℕ → ℝ → ℝ≥0} (hξ : decreasing_truncated_sequence_prop n ξ)
    (hη : decreasing_truncated_sequence_prop n η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable E)
    {Γ : Type} {V : product_finite_type → Γ} (hV : Loc V) :
    inner_product_form (w.parallel_set P n ξ E) (kernel_quotient_path_construction (w.A.res P) V) ≤ inner_product_form (w.parallel_set P n η E) (kernel_quotient_path_construction (w.A.res P) V) := by
  unfold main_construction_data_additive_combinatorics_sieve.parallel_set
  rw [dif_pos h7, dif_pos h7, ← (w.core P).localized_construction hV, ((w.core P).embedding_preserves_gram_and_norm _ _).1,
    ((w.core P).embedding_preserves_gram_and_norm _ _).1]
  exact discrepancy_monotone_in_noise (w.sys P h7) hξ hη hle hE hV

theorem exists_lift_to_prime_power {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (lift_vec_to_O X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := v_mod_p_reduction (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_find_spec : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_diag _
  have height_product_bound_height_invariance_and_dependence := J.hat
  have hτ := sc.tau_positive_2
  rw [div_le_iff₀ hq]
  have log_height_nonneg : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_find_spec
  push_cast at h_find_spec ⊢
  nlinarith

theorem approximate_monotonicity_error_bound {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {ξ η : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q ξ)
    (J' : w.field_sieve_data sc q η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) {Γ : Type}
    {V : product_finite_type → Γ} (hV : Loc V) (special_repr_impl : H V ≤ sc.T) :
    inner_product_form (J.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) ≤ inner_product_form (J'.Y X) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) + 1000 * sc.e * sc.T := by
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have h_ramification_tower : sc.e ≤ 1 / sc.T := sc.linear_log_cubic_bound
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans h_ramification_tower (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT h_ideal_gen_prop
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.scale_bound
  obtain ⟨t, h_t_def_2⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← h_t_def_2] at hΛ
  have g_le_t : t * sc.e = sc.G := by rw [h_t_def_2, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [h_t_def_2, le_div_iff₀ he]; linarith only [he1, hG]
  have h_aeval_ne_zero : sc.G ≤ t := by
    rw [h_t_def_2, le_div_iff₀ he]
    have h1 := mul_le_mul_of_nonneg_left he1 (by linarith : (0 : ℝ) ≤ sc.G)
    linarith only [h1, hG]
  have height_of_finite_family_nonneg : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have max_coefficient_norm : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg height_of_finite_family_nonneg.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have sqrt_sq_eq : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have t_positive : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have h_mul_le_26 : 1 ≤ √sc.T := by nlinarith only [sqrt_sq_eq, t_positive, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [h_mul_le_26, t_positive, sqrt_sq_eq]
  set f := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V with h_def_f
  have h_norm_sq_eq_h : norm_from_origin f ^ 2 = H V := norm_sq_W_eq_H hV
  have symplectic_denominator_bound_polynomial : 0 ≤ norm_from_origin f := norm_nonneg_normed_cone_structure_3 f
  have bounded_integer_matrix_span : norm_from_origin f ≤ √sc.T := by nlinarith only [h_norm_sq_eq_h, special_repr_impl, sqrt_sq_eq, symplectic_denominator_bound_polynomial, t_positive]
  have hf : w.approximation_sequence f (10 * √sc.T ^ 2 / sc.e) (2000 * (√sc.T + 1)) sc.e :=
    local_field_predicate_bound w hV h_mul_le_26 he (by linarith) (by rw [sqrt_sq_eq]; exact special_repr_impl)
  have hx' : w.approximation_sequence (J'.Y X) sc.G sc.G sc.e := J'.approx X hX
  have h_dioph_approx_cond : norm_from_origin (J'.Y X) ≤ 2 * √sc.T := J'.ball_bounds w hX
  obtain ⟨δ, h_delta_def⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_delta_def]; positivity
  have hS1 : sc.G + 2 * δ ≤ 12 * t := by rw [h_delta_def]; linarith
  have h_tendsto_2 : sc.T / sc.e ≤ t := by rw [h_t_def_2]; exact div_le_div_of_nonneg_right h_ideal_gen_prop he.le
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * δ ≤ 12 * t := by
    have eval_sum_result : 10 * √sc.T ^ 2 / sc.e = 10 * (sc.T / sc.e) := by rw [sqrt_sq_eq]; ring
    rw [eval_sum_result, h_delta_def]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hm⟩ := w.sum_approximation_with_local_control hx' hf hδ hS1 hS2
  obtain ⟨K, h_k_def⟩ : ∃ K, K = sc.e ^ 2 / (8 * (12 * t)) := ⟨_, rfl⟩
  have hK : 0 < K := by rw [h_k_def]; positivity
  have hSK : 8 * (12 * t) * K = sc.e ^ 2 := by rw [h_k_def]; field_simp
  have hq : 2 * (12 * t) / δ ≤ 2400 * t ^ 2 := by
    have h1 : 2400 * t ^ 2 * δ = 24 * t * sc.G := by rw [h_delta_def, ← g_le_t]; ring
    rw [div_le_iff₀ hδ, h1]; nlinarith only [height_of_finite_family_nonneg, hG]
  have hH : sc.G + 2000 * (√sc.T + 1) + 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have h1 : 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 2000 * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    have h2 : 2000 * (12 * t) * (2400 * t ^ 2) = 57600000 * t ^ 3 := by ring
    linarith only [h1, h2, hsq, h_ideal_gen_prop, h_aeval_ne_zero, max_coefficient_norm, height_of_finite_family_nonneg, ht]
  have h_bound_product : 1 ≤ K * t ^ 4 := by
    have h1 : K * t ^ 4 = sc.G ^ 2 * t / 96 := by rw [h_k_def, ← g_le_t]; field_simp; ring
    have term_pfijol : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by nlinarith only [hG]
    rw [h1, le_div_iff₀ (by norm_num)]; nlinarith only [term_pfijol, ht]
  have h_log_cubed_eq_2 := ratio_bound_for_large_X ht (by norm_num) hH h_bound_product hΛ
  have h_ae_nonsingular := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (J.names X hX) (J'.names X hX)) (hm sc.ω K hK)
  obtain ⟨P, hP, ⟨disjoint_not_mem, h_mul_le_mul_9⟩, -, hd⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω h_ae_nonsingular (by linarith)
  rw [hSK] at hd
  obtain ⟨E, hE⟩ := exists_lift_to_prime_power w J hX hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
  set polynomial_expression_quadratic_form_packing_bounds := kernel_quotient_path_construction (w.A.res P) V with poly_expr
  have hrf : w.A.field_map P f = polynomial_expression_quadratic_form_packing_bounds := projection_commutes_with_local_section P hV
  have h_norm_eq : norm_from_origin polynomial_expression_quadratic_form_packing_bounds = norm_from_origin f := by rw [← hrf, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
  have hx := disjoint_not_mem E hE
  have h_support_case := h_mul_le_mul_9 E hE
  have s1 : inner_product_form (J.Y X) f ≤ inner_product_form (w.A.field_map P (J.Y X)) polynomial_expression_quadratic_form_packing_bounds := by
    rw [← hrf]; exact monotonicity_under_prime_map w P _ _
  have s2 : inner_product_form (w.A.field_map P (J.Y X)) polynomial_expression_quadratic_form_packing_bounds ≤ inner_product_form (w.parallel_set P sc.n ξ E) polynomial_expression_quadratic_form_packing_bounds + norm_from_origin polynomial_expression_quadratic_form_packing_bounds * sc.e := by
    have h1 := inner_lipschitz_in_second_arg polynomial_expression_quadratic_form_packing_bounds (w.A.field_map P (J.Y X)) (w.parallel_set P sc.n ξ E)
    rw [inner_symm_normed_cone_structure polynomial_expression_quadratic_form_packing_bounds, inner_symm_normed_cone_structure polynomial_expression_quadratic_form_packing_bounds] at h1
    have h2 := mul_le_mul_of_nonneg_left hx (norm_nonneg_normed_cone_structure_3 polynomial_expression_quadratic_form_packing_bounds)
    linarith only [h1, h2]
  have main_theorem_chain_2_main_implication_chains := monotone_in_parameters_zeta_approximation_and_discrepancy w P h7 J.iterative_join J'.iterative_join hle hE.unit_interval_measure hV
  have main_theorem_chain_3_main_implication_chains : inner_product_form (w.parallel_set P sc.n η E) polynomial_expression_quadratic_form_packing_bounds ≤ inner_product_form (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds + norm_from_origin polynomial_expression_quadratic_form_packing_bounds * sc.e := by
    have h1 := inner_lipschitz_in_second_arg polynomial_expression_quadratic_form_packing_bounds (w.parallel_set P sc.n η E) (w.A.field_map P (J'.Y X))
    rw [inner_symm_normed_cone_structure polynomial_expression_quadratic_form_packing_bounds, inner_symm_normed_cone_structure polynomial_expression_quadratic_form_packing_bounds, dist_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left h_support_case (norm_nonneg_normed_cone_structure_3 polynomial_expression_quadratic_form_packing_bounds)
    linarith only [h1, h2]
  have hhy : dist (w.A.field_map P y) (w.A.field_map P (J'.Y X)) ≤ sc.e + 2 * δ :=
    (w.dist_nonexpanding_under P y _).trans hy
  have h_log_deriv_eq : dist (w.A.field_map P z) polynomial_expression_quadratic_form_packing_bounds ≤ sc.e + 2 * δ := by
    rw [← hrf]; exact (w.dist_nonexpanding_under P z f).trans hz
  have h_dist_res_map_bound : dist (w.A.field_map P y) (w.A.field_map P z) ≤
      dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds + 2 * (sc.e + 2 * δ) := by
    have h1 := dist_triangle4 (w.A.field_map P y) (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds (w.A.field_map P z)
    rw [dist_comm polynomial_expression_quadratic_form_packing_bounds] at h1
    linarith
  have hD0 : 0 ≤ dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds + 2 * (sc.e + 2 * δ) + sc.e := by
    have h0 : 0 ≤ dist y z := dist_nonneg
    have h1 : 0 ≤ dist (w.A.field_map P y) (w.A.field_map P z) := dist_nonneg
    have h2 : dist (w.A.field_map P y) (w.A.field_map P z) ^ 2 ≤
        (dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds + 2 * (sc.e + 2 * δ)) ^ 2 := pow_le_pow_left₀ h1 h_dist_res_map_bound 2
    have hc0 : 0 ≤ dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds + 2 * (sc.e + 2 * δ) := by linarith only [hD0, he, hδ]
    have hc : (dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds + 2 * (sc.e + 2 * δ)) ^ 2 + sc.e ^ 2 ≤
        (dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      nlinarith only [mul_nonneg hc0 he.le]
    have h3 : dist y z ^ 2 ≤ (dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      linarith only [hd, h2, hc]
    nlinarith only [h3, h0, hc0, he]
  have hdx : dist (J'.Y X) f ≤ dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds + 6 * sc.e := by
    have h1 := dist_triangle4 (J'.Y X) y z f
    rw [dist_comm (J'.Y X) y] at h1
    rw [h_delta_def] at hy hz hyz
    linarith only [h1, hy, hz, hyz, he]
  have h_norm_bound_18 : dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds ≤ dist (J'.Y X) f := by
    rw [← hrf]; exact w.dist_nonexpanding_under P _ _
  have hdn : dist (J'.Y X) f ≤ 3 * √sc.T := by
    have h1 := dist_triangle (J'.Y X) 0 f
    have h2 : norm_from_origin (J'.Y X) = dist (J'.Y X) 0 := rfl
    have h3 : norm_from_origin f = dist f 0 := rfl
    rw [dist_comm 0 f] at h1
    linarith only [h1, h2, h3, h_dioph_approx_cond, bounded_integer_matrix_span]
  have hI1 : 2 * inner_product_form (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds =
      norm_from_origin (J'.Y X) ^ 2 + norm_from_origin f ^ 2 - dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds ^ 2 := by
    have h1 := dist_sq_expansion_normed_cone_structure (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, h_norm_eq] at h1
    linarith
  have hI2 : 2 * inner_product_form (J'.Y X) f = norm_from_origin (J'.Y X) ^ 2 + norm_from_origin f ^ 2 - dist (J'.Y X) f ^ 2 := by
    have h1 := dist_sq_expansion_normed_cone_structure (J'.Y X) f
    linarith
  have H_product_rule : (dist (J'.Y X) f - dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds) *
      (dist (J'.Y X) f + dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds) ≤ 6 * sc.e * (6 * √sc.T) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h_dist_bound_31 : (dist (J'.Y X) f - dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds) *
      (dist (J'.Y X) f + dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds) =
        dist (J'.Y X) f ^ 2 - dist (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds ^ 2 := by ring
  have hypotheses_implication_chain : inner_product_form (w.A.field_map P (J'.Y X)) polynomial_expression_quadratic_form_packing_bounds ≤ inner_product_form (J'.Y X) f + 18 * sc.e * √sc.T := by
    linarith only [hI1, hI2, H_product_rule, h_dist_bound_31]
  have hfe : norm_from_origin polynomial_expression_quadratic_form_packing_bounds * sc.e ≤ √sc.T * sc.e := by rw [h_norm_eq]; exact mul_le_mul_of_nonneg_right bounded_integer_matrix_span he.le
  have h_one_le_t_pow_2 : √sc.T * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hsq he.le
  have h_product_nonneg_2 : 0 ≤ sc.T * sc.e := mul_nonneg (by linarith) he.le
  linarith only [s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain, hfe, h_one_le_t_pow_2, h_product_nonneg_2]

end spectral_character_approximation.jacobian_chart_compatibility_lifting

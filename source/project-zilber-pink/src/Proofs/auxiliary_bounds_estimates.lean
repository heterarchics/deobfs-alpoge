import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)

variable {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n}

private theorem U_ge_two (h : L.lifting_hypotheses) : (2 : ℝ) ≤ L.U := by
  have lam_ge_hundred : (100 : ℝ) ≤ L.U := by exact_mod_cast h.U_at_least_100.1
  linarith

private theorem U_pow_ge_two (h : L.lifting_hypotheses) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (U_ge_two h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (U_ge_two h)) hk.ne')

private theorem q_pow_ge_one (h : L.lifting_hypotheses) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (U_ge_two h))

private theorem lam_ge_one_parameter_bounds_inequalities (h : L.lifting_hypotheses) : (1 : ℝ) ≤ L.S.lam := (q_pow_ge_one h 30).trans h.lam.1

private theorem J_nonneg_main_estimates_and_descent_3 (h : L.lifting_hypotheses) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1

private theorem lift_h_nonneg (h : L.lifting_hypotheses) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (J_nonneg_main_estimates_and_descent_3 h)) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem top_nonneg_main_estimates_and_descent_3 (h : L.lifting_hypotheses) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (J_nonneg_main_estimates_and_descent_3 h)

private theorem nat_mul_h_le_top (h : L.lifting_hypotheses) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (J_nonneg_main_estimates_and_descent_3 h)) (q_pow_ge_one h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (lift_h_nonneg h) (Nat.cast_nonneg _)
    _ = L.top := by rw [auxiliary_structure_sieve_bilinear_intersection_axioms.top]; ring

private theorem energy_bound_implies_S_property (h : L.lifting_hypotheses) {y : A.M.F} {E : ℝ} (hy : A.equivariant_module L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.main_arithmetic_geometry_results y := by
  obtain ⟨fin, scaled_ker_projection, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.cubic_rational_function_identity :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.U_at_least_100.1]) 15)).trans h.low.1
  have h_sum_le_height : 2 * L.top ≤ L.S.data_structure_height_bounds_and_theta_series_approximation :=
    (mul_le_mul_of_nonneg_right (U_pow_ge_two h (by norm_num : 0 < 16)) (top_nonneg_main_estimates_and_descent_3 h)).trans
      h.low.2.1
  exact ⟨fin, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.mono scaled_ker_projection hρ, hD.trans (hE.trans h_sum_le_height)⟩

private theorem scaled_c0_lambda_sq_le_h (h : L.lifting_hypotheses) : L.S.entropy_bound_m ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (lift_h_nonneg h)
  have hR : (1 : ℝ) ≤ L.S.cubic_rational_function_identity := by exact_mod_cast L.S.one_le
  have h_cubic : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [U_ge_two h]) 3
  have hsq : (L.S.cubic_rational_function_identity : ℝ) ^ 2 ≤ (L.S.cubic_rational_function_identity : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have iterate_product_le : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := U_pow_ge_two h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this h_cubic.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3 := by positivity
  have left_kernel_of_one_minus_eps : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (J_nonneg_main_estimates_and_descent_3 h) (one_le_pow₀ (lam_ge_one_parameter_bounds_inequalities h))
  rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h, le_div_iff₀ h_cubic, algebraic_cocycle_data.entropy_bound_m]
  calc 2 * L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3) := mul_le_mul_of_nonneg_right iterate_product_le hc₀
    _ ≤ L.J := h.error_term_def
    _ ≤ _ := left_kernel_of_one_minus_eps

private theorem iterate_subset_prev (h : L.lifting_hypotheses) : L.S.transpose_2 ≤ L.ε / 2 := by
  have l_pos_pow5 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [U_ge_two h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [auxiliary_structure_sieve_bilinear_intersection_axioms.ε, le_div_iff₀ l_pos_pow5]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (U_pow_ge_two h (by norm_num)) l_pos_pow5.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]

private theorem S_le_mu1 (h : L.lifting_hypotheses) (h0 : 0 ≤ L.S.sieve_constant) : L.S.sieve_constant ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (q_pow_ge_one h 15)).trans h.sieve_constant.1

private theorem exp_bound_by_pi (h : L.lifting_hypotheses) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.linear_poly_t - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.linear_poly_t - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.linear_poly_t - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (U_pow_ge_two h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.normalized_squared_norm.2.2.1

private theorem neg_x_exp_bound_by_pi (h : L.lifting_hypotheses) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (exp_bound_by_pi h hk)
  have : 0 ≤ (n : ℝ) * L.S.linear_poly_t := mul_nonneg (Nat.cast_nonneg _) h.normalized_squared_norm.2.2.2.1
  linarith

theorem implication_chain_main_result_main_estimates_and_descent_2 : implication_chain_to_sieve_bilinear_intersection_axioms_7 := by
  intro embedding_bounds_implies_sieve_2 transfer carry_property_2 implication_chain_four finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z one_point_weighted_sum_probabilistic_independence_bounds
  have K := embedding_bounds_implies_sieve_2 L.S
  have h_trans_basis_2 : realizes_L (Z ∘ Sum.inl) z 0 := bounded_height_framework.E.all_axioms_conjunction_holds.1 Z _ 0 one_point_weighted_sum_probabilistic_independence_bounds .inl
  have h_transcendence_basis_2 : realizes_L (Z ∘ Sum.inr) z' 0 := bounded_height_framework.E.all_axioms_conjunction_holds.1 Z _ 0 one_point_weighted_sum_probabilistic_independence_bounds .inr
  obtain ⟨y₁, obj₁, h_lift_proof_2⟩ := lift _ h_trans_basis_2
  obtain ⟨y₂, obj₂, h_lift_7⟩ := lift' _ h_transcendence_basis_2
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.finsupp_of_tuple
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.finsupp_of_tuple
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.finsupp_of_tuple
  have ht := ok.ht
  have h_sup_le : L.S.main_arithmetic_geometry_results y₁ := energy_bound_implies_S_property hL obj₁ (by linarith [nat_mul_h_le_top hL hc₁])
  have h_right_2 : L.S.main_arithmetic_geometry_results y₂ := energy_bound_implies_S_property hL obj₂ (by linarith [nat_mul_h_le_top hL hc₂])
  obtain ⟨h_pred_trace_2, transfer_result_5, transfer_result_4⟩ := transfer L.S y₁ y₂ h_sup_le h_right_2
  have rep : L.S.multiplicative_homomorphism_structure Z (sum_elim_weight w w') (sum_elim_coeff a a') (y₁ ⊞₂ y₂)
      (c * L.ε + c' * L.ε + L.S.transpose_2) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.sieve_constant) := by
    refine K.mono (K.and (K.and h_lift_proof_2 h_lift_7) transfer_result_4) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := implication_chain_four L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => one_point_weighted_sum_probabilistic_independence_bounds.1 _) (fun α => one_point_weighted_sum_probabilistic_independence_bounds.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, Z_satisfies_relation⟩ := r
    refine ⟨fr, fun E hE => Z_satisfies_relation E ?_⟩
    obtain ⟨u, perm_cond_apply⟩ := hE
    exact ⟨u, perm_cond_apply.trans (by linarith [hL.normalized_squared_norm.1])⟩
  have height_bind_le : L.S.compatible_family_truncated_gauge_approximation Z L.π := by
    intro P hP
    obtain ⟨E, u, perm_cond_apply⟩ := (carry_property_2 Z _ L.x one_point_weighted_sum_probabilistic_independence_bounds).1 L.S ok.tower_one_lower_bound P hP
    exact ⟨E, u, perm_cond_apply.trans (exp_bound_by_pi hL ok.card)⟩
  obtain ⟨g, hg⟩ := (carry_property_2 Z _ L.x one_point_weighted_sum_probabilistic_independence_bounds).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : primrec_fst_of_tuple (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [primrec_fst_of_tuple]
  rw [e] at hg
  have off : bounded_prime_predicate (transformed_process g (primrec_fst_of_tuple id Z)) Z L.π := le_trans hg (neg_x_exp_bound_by_pi hL ok.card)
  have h_obtain_mid : A.D (y₁ ⊞₂ y₂) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [scaled_c0_lambda_sq_le_h hL]
  obtain ⟨vanishing_eventually, -, -⟩ := obj₁
  obtain ⟨h_nonzero_vanishing, -, -⟩ := obj₂
  obtain ⟨y, h_witness_94, h_finish_result⟩ := finish L hL Z Z id (sum_elim_weight w w') (sum_elim_weight w w')
    (sum_elim_coeff a a') (y₁ ⊞₂ y₂) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.transpose_2) (c * L.μ₁ + c' * L.μ₁ + L.S.sieve_constant)
    one_pos (vanishing_eventually.box h_nonzero_vanishing) h_obtain_mid (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) height_bind_le one_point_weighted_sum_probabilistic_independence_bounds.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, h_witness_94, K.mono h_finish_result (by push_cast; linarith [S_le_mu1 hL transfer_result_5]) fun P _ hq => ?_⟩
  obtain ⟨fr, Z_satisfies_relation⟩ := hq
  exact ⟨fr, fun E hE => (Z_satisfies_relation E hE).trans (by push_cast; linarith [iterate_subset_prev hL])⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

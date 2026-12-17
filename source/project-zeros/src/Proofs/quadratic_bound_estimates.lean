module
public import Proofs.quadratic_sieve_bounds
public import Proofs.energy_bound_induction
public import Proofs.security_energy_bound
public import Proofs.diophantine_approximation_bounds_2
public import Proofs.step_projection_volume
public import Proofs.step_function_lipschitz
public import Proofs.frobenius_twist_construction
public import Proofs.zeta_frobenius_convergence
public import Proofs.projection_orth_decomp
public import Proofs.riemann_sum_norm_bounds
public import Proofs.joint_measure_shifts
public import Proofs.normed_cone_structure
public import Proofs.projection_norm_lipschitz
public import Proofs.admissible_density_projection
public import Proofs.sieve_constant_bounds


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6.auxiliary_inequalities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem truncation_idempotent_on_truncated {A : matroid_structure_entropy_decomposition_determinant_3} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) : (t • u).is_rat_trunc (R : ℝ≥0) = t • u := by
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ height_of_finite_family_nonneg, neg_mul, div_mul_cancel₀ _ height_of_finite_family_nonneg.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) height_of_finite_family_nonneg

theorem scaled_element_close {A : matroid_structure_entropy_decomposition_determinant_3} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : step_function_threshold_probabilistic_independence_bounds u (R / t)) (hud : dist u x ≤ o) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : top_val (A.M.Sub Unit) = 1 := submodule_index_one A
  have inverse_complexity_factor : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • x).is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [truncation_idempotent_on_truncated ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • x).is_rat_trunc (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
    have h3 := dist_triangle ((t • x).is_rat_trunc (R : ℝ≥0)) (t • u) (t • x)
    linarith [dist_comm (t • u) (t • x)]
  have h3 := dist_triangle (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ((t • x).is_rat_trunc (R : ℝ≥0)) (t • x)
  linarith [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ((t • x).is_rat_trunc (R : ℝ≥0))]

theorem logarithmic_threshold_lower_bound {c : ℕ} (hc : 1 ≤ c) {sc : sieve_parameter_context} {g : Parameters} (hR : main_hypothesis_bundle_main_sieve_estimate c sc g) {Θ : ℝ}
    (beta_in_t : Real.log (g.β * sc.T) ≤ Θ) (h_sep : sc.n * Real.log sc.Y ≤ Θ) : 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ := by
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_sc_lower_bound
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hc
    linarith
  have h_product_ge_one : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.log_Y_at_least_one
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith

theorem linear_exponential_inequality (c : ℕ) (hc : 20 ≤ c) : 10 * c + 116 ≤ 2 ^ (c - 1) := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h : 2 ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
      ring
    rw [h]
    omega

theorem polynomial_exponential_bound_auxiliary_inequalities {c : ℕ} (hc : 20 ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) :
    (10 * (c : ℝ) + 116) * Θ ≤ Θ ^ c := by
  have h1 : (10 * (c : ℝ) + 116) ≤ 2 ^ (c - 1) := by exact_mod_cast linear_exponential_inequality c hc
  have h2 : (2 : ℝ) ^ (c - 1) ≤ Θ ^ (c - 1) := pow_le_pow_left₀ (by norm_num) hΘ _
  have h3 : Θ ^ c = Θ ^ (c - 1) * Θ := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h3]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith)

theorem square_leq_implies_leq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  push_neg at hc
  nlinarith

set_option maxHeartbeats 800000 in
theorem quadratic_bound_on_a {k σ s T sq dg P n hi M Θ nat_matrix_to_real L2 a : ℝ} (hk : 3 ≤ k) (hσ1 : 1 ≤ σ) (hs0 : 0 ≤ s)
    (h_tendsto_zero_3 : s ≤ σ) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M) (hP0 : 0 ≤ P) (hn : n ≤ Θ) (quadratic_form_real_part_nonnegativity : 0 ≤ n)
    (hΘ : 2 ≤ Θ) (hcR : 0 ≤ nat_matrix_to_real) (l_pos : 0 ≤ L2) (complexification_tensor_lift : L2 ≤ 1) (hsq : sq ≤ M * n)
    (main_theorem_assembly_3 : -(M * n * hi) ≤ dg) (hhi : 0 ≤ hi) (h4 : 4 * hi ≤ k * σ) (ha : 0 ≤ a)
    (h_pow_le_35 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      nat_matrix_to_real * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    a ≤ (nat_matrix_to_real + 5) * M * Θ := by
  have h_sigma_exists : 0 ≤ σ := by linarith
  have hK0 : 0 < k * σ := mul_pos (by linarith) (by linarith)
  have hK2 : 0 ≤ (k * σ) ^ 2 := sq_nonneg _
  have omega1_relation : 0 ≤ M := by linarith
  have h_power_ineq_6 : M * n ≤ M * Θ := mul_le_mul_of_nonneg_left hn omega1_relation
  have h_mn_nonneg : 0 ≤ M * n := mul_nonneg omega1_relation quadratic_form_real_part_nonnegativity
  have t1 : k ^ 2 * σ ^ 2 * sq ≤ (k * σ) ^ 2 * (M * Θ) := by
    have h := mul_le_mul_of_nonneg_left (hsq.trans h_power_ineq_6) hK2
    calc k ^ 2 * σ ^ 2 * sq = (k * σ) ^ 2 * sq := by ring
      _ ≤ _ := h
  have t2 : -(2 * k * σ * dg) ≤ (k * σ) ^ 2 * (M * Θ) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left main_theorem_assembly_3 (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h2 : M * n * hi ≤ M * n * (k * σ / 4) := mul_le_mul_of_nonneg_left (by linarith) h_mn_nonneg
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h5 := mul_le_mul_of_nonneg_left h_power_ineq_6 hK2
    linarith
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : 2 * P * n * hi ^ 2 * L2 ≤ (k * σ) ^ 2 * (M * Θ) / 8 := by
    have norm_le_one_2 : hi ≤ k * σ / 4 := by linarith
    have hh : hi ^ 2 ≤ (k * σ) ^ 2 / 16 := by linarith [mul_le_mul norm_le_one_2 norm_le_one_2 hhi (by linarith)]
    have h_find_spec : P * n ≤ M * Θ := mul_le_mul hP hn quadratic_form_real_part_nonnegativity (by linarith)
    have h_product_bound_8 : P * n * L2 ≤ M * Θ := by
      linarith [mul_le_of_le_one_right (mul_nonneg hP0 quadratic_form_real_part_nonnegativity) complexification_tensor_lift]
    have commuting_prod_ne_zero : 0 ≤ P * n * L2 := mul_nonneg (mul_nonneg hP0 quadratic_form_real_part_nonnegativity) l_pos
    have h := mul_le_mul (by linarith : 2 * (P * n * L2) ≤ 2 * (M * Θ)) hh (sq_nonneg hi) (by linarith [mul_nonneg omega1_relation (by linarith : (0 : ℝ) ≤ Θ)])
    linarith
  have hX : k ^ 2 * σ * s ≤ (k * σ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left h_tendsto_zero_3 (mul_nonneg (sq_nonneg k) h_sigma_exists)]
  have h_deg : 0 ≤ nat_matrix_to_real * (M ^ 2 * Θ + 1) := mul_nonneg hcR (by linarith [mul_nonneg (sq_nonneg M) (by linarith : (0 : ℝ) ≤ Θ)])
  have symplectic_action_implies_matrix_en := mul_le_mul_of_nonneg_left hX h_deg
  have height_decrease_and_nor_bound_conclusion : k ^ 2 * σ * (σ / T) ≤ (k * σ) ^ 2 := by
    have h1 : σ / T ≤ σ := div_le_self h_sigma_exists hT
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg k) h_sigma_exists)
    linarith
  have hV : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) omega1_relation]
  have h_sq_ineq : M ^ 2 * Θ ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (1 : ℝ) ≤ Θ)) (sq_nonneg M)]
  have hV2 : 2 * (M * Θ) ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hV (by linarith : (0 : ℝ) ≤ M * Θ)]
  have hc : M * Θ * (13 / 8) + nat_matrix_to_real * (M ^ 2 * Θ + 1) + 1 ≤ ((nat_matrix_to_real + 5) * M * Θ) ^ 2 := by
    have e : ((nat_matrix_to_real + 5) * M * Θ) ^ 2 = (nat_matrix_to_real ^ 2 + 10 * nat_matrix_to_real + 25) * (M * Θ) ^ 2 := by ring
    rw [e]
    have hV4 : 4 ≤ (M * Θ) ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left h_sq_ineq hcR, mul_nonneg (sq_nonneg nat_matrix_to_real) (sq_nonneg (M * Θ)),
      mul_le_mul_of_nonneg_left hV4 hcR]
  have h5 := mul_le_mul_of_nonneg_left hc hK2
  have hsum : (k * σ * a) ^ 2 ≤ (k * σ * ((nat_matrix_to_real + 5) * M * Θ)) ^ 2 := by
    linarith [h_pow_le_35, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion, h5]
  have corollary_Q : 0 ≤ k * σ * ((nat_matrix_to_real + 5) * M * Θ) := by
    have : 0 ≤ (nat_matrix_to_real + 5) * M * Θ := mul_nonneg (mul_nonneg (by linarith) omega1_relation) (by linarith)
    exact mul_nonneg hK0.le this
  have reduction_coordinate_height_dichotomy := square_leq_implies_leq corollary_Q hsum
  exact le_of_mul_le_mul_left reduction_coordinate_height_dichotomy hK0

set_option maxHeartbeats 800000 in
theorem quadratic_bound_on_F {k σ s T sq dg P n hi M Θ nat_matrix_to_real dual_map_x L2 a b F : ℝ}
    (hk : 0 ≤ k) (bounded_dependence_3 : σ = s * s) (hs : 1 ≤ s) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M)
    (hP0 : 0 ≤ P) (hn : n ≤ Θ) (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hΘ : 2 ≤ Θ) (hcR : 0 ≤ nat_matrix_to_real) (l_pos : 0 ≤ L2) (complexification_tensor_lift : L2 ≤ 1)
    (hb : b = (nat_matrix_to_real + 5) * M * Θ) (hQ : (10 * nat_matrix_to_real + 116) * Θ ≤ dual_map_x) (hF0 : 0 ≤ F)
    (hF : F ≤ k * σ * a + k * (4 + 5 * (σ / T))) (hab : a ≤ b)
    (h_pow_le_35 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      nat_matrix_to_real * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    F ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg +
      dual_map_x * M * (hi ^ 2 + M * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) := by
  have hs0 : 0 ≤ s := by linarith
  have hσ1 : 1 ≤ σ := by rw [bounded_dependence_3]; exact one_le_mul_of_one_le_of_one_le hs hs
  have h_sigma_exists : 0 ≤ σ := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have omega1_relation : 0 ≤ M := by linarith
  have hu0 : 0 ≤ σ / T := div_nonneg h_sigma_exists valuation_subring_integral.le
  have h_perm_eighth : σ / T ≤ σ := div_le_self h_sigma_exists hT
  have corollary_Q : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg (mul_nonneg (by linarith) omega1_relation) (by linarith)
  have transfer_prop_a : 0 ≤ k ^ 2 := sq_nonneg k
  have h_nonneg_53 : 0 ≤ k ^ 2 * σ := mul_nonneg transfer_prop_a h_sigma_exists
  have h_log_height_nonneg_4 : 0 ≤ k ^ 2 * σ * s := mul_nonneg h_nonneg_53 hs0
  have log_height_nonneg : 0 ≤ k ^ 2 * σ * (σ / T) := mul_nonneg h_nonneg_53 hu0
  have e1 : k ^ 2 * σ ≤ k ^ 2 * σ * s := le_mul_of_one_le_right h_nonneg_53 hs
  have h_one_le_mul_6 : 1 ≤ σ * s := one_le_mul_of_one_le_of_one_le hσ1 hs
  have e2 : k ^ 2 ≤ k ^ 2 * σ * s := by linarith [mul_le_mul_of_nonneg_left h_one_le_mul_6 transfer_prop_a]
  have eval_rename_sum_inr_eq_aeval_map : k ^ 2 * (σ / T) ≤ k ^ 2 * σ * (σ / T) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right transfer_prop_a hσ1) hu0
  have bounded_rational_projection_from_linear_map : k ^ 2 * (σ / T) ^ 2 ≤ k ^ 2 * σ * (σ / T) := by
    have h : (σ / T) ^ 2 ≤ σ * (σ / T) := by linarith [mul_le_mul_of_nonneg_right h_perm_eighth hu0]
    linarith [mul_le_mul_of_nonneg_left h transfer_prop_a]
  have h1 : F ^ 2 ≤ (k * σ * a + k * (4 + 5 * (σ / T))) ^ 2 := pow_le_pow_left₀ hF0 hF 2
  have h2 : (k * σ * a) * (k * (4 + 5 * (σ / T))) ≤ (k * σ * b) * (k * (4 + 5 * (σ / T))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (mul_nonneg hk h_sigma_exists))
      (mul_nonneg hk (by linarith))
  have h3 := mul_le_mul_of_nonneg_left e1 corollary_Q
  have h_card_bound_59 : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) omega1_relation]
  have hM2 : 1 ≤ M ^ 2 := by linarith [mul_le_mul hM hM zero_le_one omega1_relation]
  have one_le_m_sq_theta : 1 ≤ M ^ 2 * Θ := by linarith [mul_le_mul hM2 (by linarith : (1 : ℝ) ≤ Θ) zero_le_one (sq_nonneg M)]
  have m_le_m_sq : M * Θ ≤ M ^ 2 * Θ := by
    linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left omega1_relation hM) (by linarith : (0 : ℝ) ≤ Θ)]
  have c1 : 2 * P * n * L2 ≤ dual_map_x * M := by
    have h_find_spec : P * n ≤ M * Θ := mul_le_mul hP hn quadratic_form_real_part_nonnegativity (by linarith)
    have h := mul_le_mul_of_nonneg_right hQ omega1_relation
    linarith [mul_le_of_le_one_right (mul_nonneg hP0 quadratic_form_real_part_nonnegativity) complexification_tensor_lift, mul_nonneg hcR (mul_nonneg omega1_relation (by linarith : (0 : ℝ) ≤ Θ))]
  have c2 : nat_matrix_to_real * (M ^ 2 * Θ + 1) + 8 * b + 16 ≤ dual_map_x * M ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hQ (sq_nonneg M)
    rw [hb]
    linarith [mul_le_mul_of_nonneg_left one_le_m_sq_theta hcR, mul_le_mul_of_nonneg_left m_le_m_sq hcR]
  have matrix_divisibility_implies_subspace_preservation : 10 * b + 66 ≤ dual_map_x * M := by
    have h := mul_le_mul_of_nonneg_right hQ omega1_relation
    rw [hb]
    linarith [mul_nonneg hcR (mul_nonneg omega1_relation (by linarith : (0 : ℝ) ≤ Θ))]
  have f1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg hi)
  have f2 := mul_le_mul_of_nonneg_right c2 h_log_height_nonneg_4
  have swap_first_second_components := mul_le_mul_of_nonneg_right matrix_divisibility_implies_subspace_preservation log_height_nonneg
  linarith [h1, h2, h3, h_pow_le_35, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, f1, f2, swap_first_second_components]

end spectral_character_approximation.global_zeta_properties.diophantine_approximation_bounds_6.auxiliary_inequalities

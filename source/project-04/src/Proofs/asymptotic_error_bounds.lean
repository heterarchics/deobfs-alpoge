import Proofs.diophantine_approximation_estimates

noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

private theorem power_bound_10_to_9 {u L : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 1 ≤ 2 * L * u ^ 40) :
    10 ^ 9 ≤ L * u ^ 30 := by
  by_contra h
  push Not at h
  have small : u ^ 10 ≤ (1 / 1000) ^ 10 := pow_le_pow_left₀ hu0.le hu 10
  have split : L * u ^ 40 = L * u ^ 30 * u ^ 10 := by ring
  have pos : 0 < u ^ 10 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h.le pos.le]

private theorem polynomial_bound_u4_u7_u11 {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 ≤ u := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have h3 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu 3
  have reduction_coordinate_height_dichotomy : u ^ 6 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have eval_sum_result : u ^ 10 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have sum : u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10 ≤ 1 := by linarith
  have split : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 = u * (u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10) := by ring
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_left sum hu0.le]

private theorem ratio_bound_XD_nu {u M D X ν : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hM : 0 ≤ M) (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * M) (h_main_11 : 0 < ν - 1) (ratio : X - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1)) :
    X * (D / (ν - 1)) ≤ (1 + u) * M := by
  have h1 : X / (ν - 1) ≤ 1 + 4 * u ^ 7 := by rw [div_le_iff₀ h_main_11]; linarith
  have h4 := mul_le_mul_of_nonneg_left (polynomial_bound_u4_u7_u11 hu0 hu) hM
  calc X * (D / (ν - 1)) = D * (X / (ν - 1)) := by ring
    _ ≤ D * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_left h1 hD0
    _ ≤ (1 + u ^ 4) * M * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M + M * (u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11) := by ring
    _ ≤ (1 + u) * M := by linarith

private theorem error_term_bound_Xe {u L M X e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L) (hX : X ≤ 3 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10) (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (4 * e) ≤ u / 2 * M := by
  have h_inv_pow6_lower : u ^ 6 ≤ (1 / 1000) ^ 6 := pow_le_pow_left₀ hu0.le hu 6
  have h2 := mul_le_mul_of_nonneg_left h_inv_pow6_lower (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 2)
  calc X * (4 * e) ≤ 3 * L * u * (4 * (3 * L * u ^ 10)) :=
        mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 36 * (L ^ 2 * u ^ 5 * u ^ 6) := by ring
    _ ≤ u / 2 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 2 * M := h3

private theorem quadratic_error_bound_XKe2 {u L M X ν K e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (weight_bound_mul : 0 < ν)
    (hX : X ≤ 2 * ν) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (K * e ^ 2 / ν) ≤ u / 4 * M := by
  have h1 : X / ν ≤ 2 := by rw [div_le_iff₀ weight_bound_mul]; linarith
  have h2 : e ^ 2 ≤ (3 * L * u ^ 10) ^ 2 := pow_le_pow_left₀ he0 he 2
  have h3 : K * e ^ 2 ≤ 18 * L ^ 2 * u ^ 6 :=
    calc K * e ^ 2 ≤ K * (3 * L * u ^ 10) ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 9 * L ^ 2 * u ^ 6 * (K * u ^ 14) := by ring
      _ ≤ 9 * L ^ 2 * u ^ 6 * 2 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 18 * L ^ 2 * u ^ 6 := by ring
  have h5 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4)
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  calc X * (K * e ^ 2 / ν) = X / ν * (K * e ^ 2) := by ring
    _ ≤ 2 * (18 * L ^ 2 * u ^ 6) := mul_le_mul h1 h3 (by positivity) (by norm_num)
    _ = 36 * (L ^ 2 * u ^ 5 * u) := by ring
    _ ≤ u / 4 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M := h5

private theorem constant_term_bound_XK {u L M X K : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (sigma_tendsto_at_top : 864 ≤ L * u ^ 18)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (9 * (K + 2)) ≤ u / 4 * M := by
  have pos : 0 < u ^ 14 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  have h_pow_le_one_2 : u ^ 14 ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4 * u ^ 14)
  have h4 : 864 * (L * u) ≤ L * u ^ 18 * (L * u) := mul_le_mul_of_nonneg_right sigma_tendsto_at_top (by positivity)
  calc X * (9 * (K + 2)) * u ^ 14 = 9 * X * (K * u ^ 14 + 2 * u ^ 14) := by ring
    _ ≤ 9 * (3 * L * u) * 4 := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ u / 4 * u ^ 14 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M * u ^ 14 := by linarith

private theorem combined_asymptotic_estimate {u L w ν e K D : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 1 ≤ 2 * L * u ^ 40)
    (hw : u ^ 4 / 2 ≤ w) (hD0 : 0 ≤ D) (hD : D ≤ (1 + u ^ 4) * (L ^ 2 * w)) (h_one_le_nu : L * u ^ 2 / 2 ≤ ν)
    (h_nu_bound_3 : ν ≤ 2 * L * u) (he0 : 0 ≤ e) (he : e ≤ 2 * L * u ^ 10 + 6) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) :
    10 ≤ ν ∧ e ≤ ν / 5 ∧
      (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) ≤ (1 + 3 * u) * (L ^ 2 * w) := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have sigma_tendsto_at_top := power_bound_10_to_9 hu0 hu hL
  have h_zero_smul : 0 ≤ L := by
    by_contra h
    have : L * u ^ 30 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  have lower (k : ℕ) (hk : k ≤ 30) : 10 ^ 9 ≤ L * u ^ k :=
    sigma_tendsto_at_top.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le u1 hk) h_zero_smul)
  have shift (k m : ℕ) : L * u ^ (k + m) ≤ L * u ^ k * (1 / 1000) ^ m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have p1 := lower 1 (by norm_num)
  have p2 := lower 2 (by norm_num)
  have lower_bound_9 := lower 9 (by norm_num)
  have h_w_pos_2 := lower 10 (by norm_num)
  have h_lower_bound_10 := lower 18 (by norm_num)
  have s2 := shift 2 8
  have h_shift_result := shift 9 1
  have s1 := shift 1 9
  norm_num at s2 h_shift_result s1
  have eval_rename_sum_inr_eq_aeval_map : e ≤ 3 * L * u ^ 10 := by linarith
  have e1 : e + 14 ≤ ν := by linarith
  have hν : 10 ≤ ν := by linarith
  refine ⟨hν, by linarith, ?_⟩
  have M0 : L ^ 2 * u ^ 4 / 2 ≤ L ^ 2 * w := by
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg L)
    linarith
  have nonneg_l_sq_w : 0 ≤ L ^ 2 * w := le_trans (by positivity) M0
  have outer_measure : 0 ≤ u * (L ^ 2 * w) := mul_nonneg hu0.le nonneg_l_sq_w
  have place_wise_height_bound : ν + e + 14 ≤ 3 * L * u := by linarith
  have ratio : ν + e + 14 - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1) := by
    have h1 := mul_le_mul_of_nonneg_left h_one_le_nu (by positivity : (0 : ℝ) ≤ 4 * u ^ 7)
    have h_u_pow_7_le_one : u ^ 7 ≤ 1 := pow_le_one₀ hu0.le u1
    have h2 : 4 * u ^ 7 * (L * u ^ 2 / 2) = 2 * (L * u ^ 9) := by ring
    linarith
  have termA := ratio_bound_XD_nu hu0 hu nonneg_l_sq_w hD0 hD (by linarith) ratio
  have termB := error_term_bound_Xe hu0 hu h_zero_smul place_wise_height_bound he0 eval_rename_sum_inr_eq_aeval_map M0
  have termC := quadratic_error_bound_XKe2 (ν := ν) (X := ν + e + 14) hu0 hu (by linarith) (by linarith) hK0 hK he0 eval_rename_sum_inr_eq_aeval_map M0
  have termD := constant_term_bound_XK (X := ν + e + 14) hu0 hu h_zero_smul place_wise_height_bound hK0 hK (by linarith) M0
  have split : (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) =
      (ν + e + 14) * (D / (ν - 1)) + (ν + e + 14) * (4 * e) + (ν + e + 14) * (K * e ^ 2 / ν) +
        (ν + e + 14) * (9 * (K + 2)) := by ring
  rw [split]
  linarith

private theorem eta_function_bounds_main_result_estimates_2 {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) : 3 * η / 4 ≤ eval_option_pl_u η * (1 + η / 2) ∧ eval_option_pl_u η ≤ η := by
  have a0 : 0 < 1 + η / 2 := by linarith
  have index_three : 0 < 1 - η / 4 := by linarith
  have q0 : 0 < (1 + η / 2) / (1 - η / 4) := div_pos a0 index_three
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos q0
    rw [inv_div] at h
    have split : 1 - (1 - η / 4) / (1 + η / 2) = 3 * η / 4 / (1 + η / 2) := by field_simp; ring
    rw [split, div_le_iff₀ a0] at h
    exact h
  · have h := Real.log_le_sub_one_of_pos q0
    have h2 : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ index_three]; nlinarith
    unfold eval_option_pl_u
    linarith

private theorem eta_l_combined_bound {η l : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hl : 0 ≤ l) :
    gap_product η l ≤ (1 + η) * (lo η l ^ 2 * eval_option_pl_u η) := by
  have index_three : 0 < 1 - η / 4 := by linarith
  have hw := (eta_function_bounds_main_result_estimates_2 h0 h1).1
  refine le_of_mul_le_mul_right ?_ index_three
  have h_zero_smul : 0 ≤ lo η l := by unfold lo; positivity
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg (lo η l))
  have h3 : 0 ≤ lo η l ^ 2 * eval_option_pl_u η * (η / 4 - η ^ 2 / 4) := by
    have kronecker_delta_index : 0 ≤ eval_option_pl_u η := by nlinarith
    have : 0 ≤ η / 4 - η ^ 2 / 4 := by nlinarith
    positivity
  calc gap_product η l * (1 - η / 4) = lo η l ^ 2 * (3 * η / 4) := by unfold gap_product lo hi_embedding; ring
    _ ≤ lo η l ^ 2 * (eval_option_pl_u η * (1 + η / 2)) := h2
    _ ≤ (1 + η) * (lo η l ^ 2 * eval_option_pl_u η) * (1 - η / 4) := by nlinarith

theorem main_result_main_result_estimates_2 : parameter_inequality_chain_main_result_estimates_2 := by
  intro p n j t η l ε lemma_nat_inequality hj ε0 h_radius_2
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) lemma_nat_inequality.sigma_tendsto_at_top
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have s2 : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt t0.le
  have s_lower_bound : 1000 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) t0.le]; linarith [lemma_nat_inequality.sigma_tendsto_at_top]
  have s0 : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have us : u * s = 1 := by rw [hu]; exact inv_mul_cancel₀ s0.ne'
  have h_u_le_threshold : u ≤ 1 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left s_lower_bound u0.le]
  have hη : η = u ^ 4 := by rw [lemma_nat_inequality.width, ← s2, hu]; ring
  have eta_pos := lemma_nat_inequality.par.eta_pos
  have h_eta_ne_one := lemma_nat_inequality.par.eta_lt_quarter
  have hl : 0 ≤ l := by linarith [lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi]
  have h_zero_smul : 0 ≤ lo η l := by unfold lo; nlinarith
  have L2 : l / 2 ≤ lo η l := by unfold lo; nlinarith
  have main_composite_result_from_isomorphism : t ^ 20 * u ^ 40 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
  have hL : 1 ≤ 2 * lo η l * u ^ 40 := by
    have := mul_le_mul_of_nonneg_right lemma_nat_inequality.pow (by positivity : (0 : ℝ) ≤ u ^ 40)
    nlinarith [mul_le_mul_of_nonneg_right L2 (by positivity : (0 : ℝ) ≤ u ^ 40)]
  obtain ⟨hw1, exists_lift_with_decomposition⟩ := eta_function_bounds_main_result_estimates_2 eta_pos h_eta_ne_one
  have hw : u ^ 4 / 2 ≤ eval_option_pl_u η := by rw [← hη]; nlinarith
  have hD := eta_l_combined_bound eta_pos h_eta_ne_one hl
  have bounded_rational_projection_with_lifting_main_implication_chains : 1 + η = 1 + u ^ 4 := by rw [hη]
  rw [bounded_rational_projection_with_lifting_main_implication_chains] at hD
  have hD0 : 0 ≤ gap_product η l := by
    have e : gap_product η l = lo η l * (l * (3 * η / 4)) := by unfold gap_product lo hi_embedding; ring
    rw [e]
    positivity
  have kronecker_delta_index : 0 ≤ eval_option_pl_u η := le_trans (by positivity) hw
  have nonzero_discriminant_implies_nonzero_entries : (j : ℝ) + 1 ≤ t := by
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith [lemma_nat_inequality.order]
  have implies_surjectivity : u ^ 2 / 2 ≤ √((2 * j + 1) * eval_option_pl_u η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : eval_option_pl_u η ≤ (2 * j + 1) * eval_option_pl_u η := le_mul_of_one_le_left kronecker_delta_index (by linarith)
    nlinarith
  have root_extension_with_independence : √((2 * j + 1) * eval_option_pl_u η) ≤ 2 * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (2 * j + 1) * eval_option_pl_u η ≤ (2 * t) * η :=
      mul_le_mul (by linarith) exists_lift_with_decomposition (by linarith) (by positivity)
    have h3 : 2 * t * η = 2 * u ^ 2 := by
      have e : s ^ 2 * u ^ 4 = u ^ 2 * (u * s) ^ 2 := by ring
      rw [hη, ← s2, mul_assoc, e, us]
      ring
    nlinarith
  have h_one_le_nu : lo η l * u ^ 2 / 2 ≤ scaled_root_parameter η l j := by
    unfold scaled_root_parameter; nlinarith [mul_le_mul_of_nonneg_left implies_surjectivity h_zero_smul]
  have h_nu_bound_3 : scaled_root_parameter η l j ≤ 2 * lo η l * u := by
    unfold scaled_root_parameter; nlinarith [mul_le_mul_of_nonneg_left root_extension_with_independence h_zero_smul]
  have hε : ε ≤ 2 * u ^ 10 := by rw [← s2] at h_radius_2; rw [hu]; convert h_radius_2 using 1; ring
  have he : lo η l * ε + 6 ≤ 2 * lo η l * u ^ 10 + 6 := by nlinarith [mul_le_mul_of_nonneg_left hε h_zero_smul]
  have hK : (exists_dyadic_partition t : ℝ) * u ^ 14 ≤ 2 := by
    have h1 : (exists_dyadic_partition t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t ^ 7 * u ^ 14 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
    have h3 : u ^ 14 ≤ 1 := pow_le_one₀ u0.le (h_u_le_threshold.trans (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ u ^ 14)]
  have key := combined_asymptotic_estimate u0 h_u_le_threshold hL hw hD0 hD h_one_le_nu h_nu_bound_3 (by positivity) he (by positivity) hK
  refine ⟨key.1, key.2.1, ?_⟩
  have h3 : 3 / √t = 3 * u := by rw [← hs, hu]; ring
  have nu_nonzero_parabolic : 0 < scaled_root_parameter η l j - 1 := by linarith [key.1]
  have valuation_bound_submodule : 0 ≤ gap_product η l / (scaled_root_parameter η l j - 1) + 4 * (lo η l * ε + 6) +
      (exists_dyadic_partition t : ℝ) * (lo η l * ε + 6) ^ 2 / scaled_root_parameter η l j + 9 * ((exists_dyadic_partition t : ℝ) + 2) := by
    have h1 := div_nonneg hD0 nu_nonzero_parabolic.le
    have h2 : 0 ≤ (exists_dyadic_partition t : ℝ) * (lo η l * ε + 6) ^ 2 / scaled_root_parameter η l j :=
      div_nonneg (by positivity) (by linarith [key.1])
    have h4 : 0 ≤ lo η l * ε := by positivity
    have h5 : 0 ≤ (exists_dyadic_partition t : ℝ) := by positivity
    linarith
  unfold error_bound_expression_main_result_estimates_2
  rw [h3, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) valuation_bound_submodule) key.2.2

end bounded_height_framework.E.main_result_estimates

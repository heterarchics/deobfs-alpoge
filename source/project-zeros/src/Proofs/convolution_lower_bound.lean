module

public import Proofs.admissibility_rescaling
public import Proofs.rational_approx_sum
public import Proofs.rational_approximation_bounds_5
public import Proofs.rational_approximation_bounds_3
public import Proofs.weighted_prime_exception_bound
public import Proofs.projection_norm_lipschitz

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.convolution_lower_bound_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

set_option maxHeartbeats 800000 in
theorem convolution_lower_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (s : sieve_parameter_context) {a : ℕ → ℝ → ℝ≥0} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q]
    (hG : s.T ^ 20 ≤ s.G) (he : s.e ≤ (s.T ^ 2)⁻¹) (nonvanishing_log_representation : Real.log Q₀ ≤ s.T / 2)
    (J₀ : w.field_sieve_data s Q₀ a) (B₀ : product_finite_type → ZMod Q₀) (X : product_finite_type → ZMod q) (hBX : uniform_random_variable (shifted_pair B₀ X)) :
    w.approximation_sequence (preserves_truncation X (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨hB, hX, hi⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hBX
  have hV : uniform_random_variable (shift_label B₀ (lift_vec_to_O X)) :=
    (Indep.rel_update hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  set T := s.T with ht_def
  set G := s.G with h_zero_2
  have hT : 100 ≤ T := s.sc_T_lower_bound
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have h_t_le_sq : T ^ 20 = T ^ 17 * T ^ 3 := by ring
  have t_pow_seventeen_bound : 100 ^ 17 ≤ T ^ 17 := pow_le_pow_left₀ (by norm_num) hT 17
  have h_ideal_gen_prop : T ≤ G := le_trans (le_self_pow₀ analytic_approx (by norm_num)) hG
  have h_min_spec : 0 < G := by linarith
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have h_cubic_bound_7 : 10 ^ 30 * T ^ 3 ≤ G := by
    have h1 : (10 : ℝ) ^ 30 ≤ 100 ^ 17 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right (h1.trans t_pow_seventeen_bound) (show (0 : ℝ) ≤ T ^ 3 by positivity)
    linarith only [h2, h_t_le_sq, hG]
  have ten_pow_eighteen_le : (10 : ℝ) ^ 36 ≤ G := by
    have h1 : (100 : ℝ) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 10 ^ 30 by norm_num)
    have h3 : (10 : ℝ) ^ 30 * 100 ^ 3 = 10 ^ 36 := by norm_num
    linarith only [h2, h3, h_cubic_bound_7]
  obtain ⟨y₀, hy₀, h_approx_bound_7⟩ := J₀.approx _ hV
  have sum_nonneg_2 : H B₀ ≤ T ^ 2 := by
    rw [uniform_random_variable.H hB, ZMod.card]
    have h := mul_le_mul_of_nonneg_right analytic_approx valuation_subring_integral.le
    have e : T ^ 2 = T * T := by ring
    linarith only [nonvanishing_log_representation, h, e, valuation_subring_integral]
  have h_delta_nonneg_3 : (0 : ℝ) < 1 / (10 * T) := by positivity
  have hδ1 : 1 / (10 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨s₀, hs₀, h_rat_approx_3, -⟩ := rational_approximation_of_family w.f_prime_additive hB.1 (σ := T) (δ := 1 / (10 * T)) analytic_approx h_delta_nonneg_3 hδ1 sum_nonneg_2
  have hxw : (10 : ℝ) ^ 6 ≤ (G ^ 8) ^ 140 := by
    have h1 : (1 : ℝ) ≤ G ^ 8 := one_le_pow₀ wronskian_valuation_bounds_2
    calc (10 : ℝ) ^ 6 ≤ G := by linarith only [ten_pow_eighteen_le]
      _ ≤ G ^ 8 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
      _ ≤ (G ^ 8) ^ 140 := le_self_pow₀ h1 (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := prime_weight_structure_exists_for_large_x hxw
  have h_log_abs_norm : Real.log (T / (1 / (10 * T))) ≤ 10 * T ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < T / (1 / (10 * T)) by positivity)
    have e : T / (1 / (10 * T)) = 10 * T ^ 2 := by field_simp
    rw [e] at h ⊢
    linarith
  have h_log_nonneg_30 : 0 ≤ Real.log (T / (1 / (10 * T))) := by
    apply Real.log_nonneg
    rw [show T / (1 / (10 * T)) = 10 * T ^ 2 by field_simp]
    nlinarith
  obtain ⟨R₁, hR₁⟩ : ∃ R : ℝ, R = 20 * T * (1 + Real.log (T / (1 / (10 * T)))) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B : ℝ, B = 2000 * (T + 1) := ⟨_, rfl⟩
  rw [← hR₁, ← hB₁] at hs₀
  have h_ring_mem : 0 ≤ R₁ := by rw [hR₁]; positivity
  have h_r1_lower_bound : R₁ ≤ G := by
    have h1 : R₁ ≤ 20 * T * (1 + 10 * T ^ 2) := by
      rw [hR₁]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have implies_chain_step : T ≤ T ^ 3 := le_self_pow₀ analytic_approx (by norm_num)
    have e : 20 * T * (1 + 10 * T ^ 2) = 20 * T + 200 * T ^ 3 := by ring
    have h2 : 20 * T * (1 + 10 * T ^ 2) ≤ 10 ^ 30 * T ^ 3 := by
      rw [e]; linarith only [implies_chain_step, pow_pos valuation_subring_integral 3]
    linarith only [h1, h2, h_cubic_bound_7]
  have h_basic_open_le_2 : B₁ ≤ G := by
    have implies_chain_step : T ≤ T ^ 3 := le_self_pow₀ analytic_approx (by norm_num)
    have : 2000 * (T + 1) ≤ 10 ^ 30 * T ^ 3 := by linarith only [implies_chain_step, analytic_approx]
    rw [hB₁]; linarith only [this, h_cubic_bound_7]
  have term_pfijol : G ≤ G ^ 2 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_iso : 10 * G ≤ G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ G by linarith only [ten_pow_eighteen_le]) h_min_spec.le
    have e : G * G = G ^ 2 := by ring
    linarith only [h, e]
  have hS2 : (100 : ℝ) ≤ G ^ 2 := by linarith only [h_iso, ten_pow_eighteen_le]
  have h_inverse_g_sq_le : 1 / G ^ 2 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [h_iso, h_ideal_gen_prop])
  have rank_exp_bound : (G ^ 2) ^ 10 ≤ ω.Λ := by
    refine le_trans ?_ hΛ
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  obtain ⟨w₁, hw₁, h_sum_bound_14, -⟩ := rational_approximation_sum_existence w.f_prime_additive ω hS2 h_inverse_g_sq_le hδ1 term_pfijol (h_r1_lower_bound.trans term_pfijol) term_pfijol
    (h_basic_open_le_2.trans term_pfijol) rank_exp_bound hy₀ hs₀
  obtain ⟨R₂, hR₂⟩ : ∃ R : ℝ, R = G + R₁ + 1 / (10 * T) := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ, B = G + B₁ + 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) := ⟨_, rfl⟩
  rw [← hR₂, ← hB₂] at hw₁
  have delta_in_t : 1 / (10 * T) ≤ 1 := hδ1
  have h_log_nonneg_57 : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos h_min_spec]
  have log_g_nonneg_2 : 0 ≤ Real.log G := Real.log_nonneg wronskian_valuation_bounds_2
  have g_le_r_two : G ≤ R₂ := by rw [hR₂]; linarith
  have r2_le_3g : R₂ ≤ 3 * G := by rw [hR₂]; linarith
  have h_b2_bound_2 : B₂ ≤ G ^ 3 := by
    have hl : Real.log (G ^ 2) ≤ 2 * G := by rw [Real.log_pow]; push_cast; linarith
    have h_last_bound_3 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
    have h1 : 10 ^ 4 * (G + R₁ + 1) * Real.log (G ^ 2) ≤ 10 ^ 4 * (3 * G) * (2 * G) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hl h_last_bound_3 (by positivity)
    have h2 : (10 : ℝ) ^ 36 * G ^ 2 ≤ G ^ 3 := by
      have : G ^ 3 = G * G ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right ten_pow_eighteen_le (by positivity)
    have h3 : 2 * G + 6 * 10 ^ 4 * G ^ 2 ≤ 10 ^ 36 * G ^ 2 := by
      linarith only [h_iso, pow_pos h_min_spec 2]
    have e : 10 ^ 4 * (3 * G) * (2 * G) = 6 * 10 ^ 4 * G ^ 2 := by ring
    rw [hB₂]; linarith only [h1, h2, h3, e, h_basic_open_le_2]
  have h_r2 : 0 < R₂ := by linarith
  have omega1_relation : (0 : ℝ) < (40 * R₂ * T) ^ 2 := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(40 * R₂ * T) ^ 2⌉₊ := ⟨_, rfl⟩
  have h_pos_n : 0 < N := by rw [hN]; exact Nat.ceil_pos.2 omega1_relation
  have scaled_sq_le_n : (40 * R₂ * T) ^ 2 ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have n_upper_bound : (N : ℝ) ≤ 14401 * G ^ 4 := by
    have h1 : (N : ℝ) < (40 * R₂ * T) ^ 2 + 1 := by rw [hN]; exact Nat.ceil_lt_add_one omega1_relation.le
    have h_abs_bound_3 : 40 * R₂ * T ≤ 40 * (3 * G) * G :=
      mul_le_mul (mul_le_mul_of_nonneg_left r2_le_3g (by norm_num)) h_ideal_gen_prop valuation_subring_integral.le (by positivity)
    have h2b : 40 * (3 * G) * G = 120 * G ^ 2 := by ring
    have h3 : (40 * R₂ * T) ^ 2 ≤ (120 * G ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h_abs_bound_3.trans h2b.le) 2
    have b_norm_bound : (120 * G ^ 2) ^ 2 = 14400 * G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ G ^ 4 := one_le_pow₀ wronskian_valuation_bounds_2
    linarith
  have h_quadratic_form_lattice_bounds : G ^ 4 * G ^ 4 = G ^ 8 := by ring
  have ten_pow_le_g_pow : (10 : ℝ) ^ 36 ≤ G ^ 4 := ten_pow_eighteen_le.trans (le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num))
  have h_le_pow_2 : G ≤ G ^ 8 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_pow_le_pow_49 : G ^ 2 ≤ G ^ 8 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have valuation_subring_integrality_6 : (100 : ℝ) ≤ G ^ 8 := by linarith only [h_le_pow_2, ten_pow_eighteen_le]
  have h_inv_bound_8 : 1 / G ^ 8 ≤ 1 / (10 * T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [h_iso, h_pow_le_pow_49, h_ideal_gen_prop])
  have h_r2_le_g_pow8 : R₂ ≤ G ^ 8 := by linarith only [r2_le_3g, h_iso, h_pow_le_pow_49, h_min_spec]
  have h_b2_le_g8 : B₂ ≤ G ^ 8 := by
    have : G ^ 3 ≤ G ^ 8 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    linarith
  have h_contradiction : (N : ℝ) ≤ G ^ 8 := by
    have h := mul_le_mul_of_nonneg_right (show (14401 : ℝ) ≤ G ^ 4 by linarith only [ten_pow_le_g_pow])
      (show (0 : ℝ) ≤ G ^ 4 by positivity)
    linarith only [h, h_quadratic_form_lattice_bounds, n_upper_bound]
  obtain ⟨w₂, hw₂, h_approximation_bound, -⟩ := approximation_with_local_data w.f_prime_additive ω valuation_subring_integrality_6 h_inv_bound_8 hδ1 h_r2_le_g_pow8 h_b2_le_g8 hX.1 hw₁ h_pos_n h_contradiction
    (σ := 1) one_pos le_rfl hΛ
  refine ⟨w₂, hw₂.mono ?_ ?_, ?_⟩
  · have h1 : G ^ 2 ≤ G ^ 10 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    linarith only [h1, h_iso, wronskian_valuation_bounds_2, r2_le_3g, delta_in_t]
  · have h_ten_pow_le : Real.log (G ^ 8) ≤ 8 * G := by rw [Real.log_pow]; push_cast; linarith
    have log_pow_nonneg : 0 ≤ Real.log (G ^ 8) := by rw [Real.log_pow]; positivity
    have hR1 : R₂ + 1 ≤ 4 * G := by linarith
    have H_product_rule : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1) * Real.log (G ^ 8) ≤
        4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G)     * (8 * G) := by
      have h0 : (0 : ℝ) ≤ 4 * 10 ^ 5 * (N : ℝ)     := by positivity
      have hA : 4 * 10 ^ 5 * (N : ℝ) ≤ 4 * 10 ^    5 * (14401 * G ^ 4) := by linarith
      have hB : 4 * 10 ^ 5 * (N : ℝ) * (R₂ + 1)    ≤ 4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) :=
        mul_le_mul hA hR1 (by linarith) (by positivity)
      exact mul_le_mul hB h_ten_pow_le log_pow_nonneg (by positivity)
    have gram_det_to_integrality : (4 * 10 ^ 5 * (14401 * G ^ 4) * (4 * G) * (8 * G) : ℝ) = 184332800000 * G ^ 6 := by ring
    have eval_sum_result : 10 ^ 12 * G ^ 6 ≤ G ^ 10 := by
      have e : G ^ 10 = G ^ 4 * G ^ 6 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans   (by norm_num) ten_pow_le_g_pow) (by positivity)
    have h_radical_pos : G ^ 3 ≤ G ^ 6 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ G ^ 6 := one_le_pow₀ wronskian_valuation_bounds_2
    linarith only [H_product_rule, gram_det_to_integrality, eval_sum_result, h_radical_pos, h_b2_bound_2, reduction_coordinate_height_dichotomy]
  ·
    have hsq : 40 * R₂ * T ≤ Real.sqrt N := by
      rw [← Real.sqrt_sq (show 0 ≤ 40 * R₂ * T by positivity)]
      exact Real.sqrt_le_sqrt scaled_sq_le_n
    have hq : 2 * R₂ / Real.sqrt N ≤ 1 / (20 * T) := by
      have hpos : 0 < 40 * R₂ * T := by positivity
      calc 2 * R₂ / Real.sqrt N ≤ 2 * R₂ / (40 * R₂ * T) :=
            div_le_div_of_nonneg_left (by positivity) hpos hsq
        _ = 1 / (20 * T) := by
            have : R₂ ≠ 0 := by positivity
            field_simp; ring
    have d2 : dist (preserves_truncation X w₁) (preserves_truncation X (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)) ≤
        dist w₁ (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) := field_lifting_and_implicit_function.map_is_lipschitz_projection_norm_quasirandom_bounds X _ _
    have d3 := dist_triangle w₁ (y₀ ⊞₂ s₀) (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)
    have linear_combination_bounded_by_exponential := normed_smul_metric_space.op_lipschitz y₀ s₀ (J₀.Y (shift_label B₀ (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀)
    have complex_sum_bounded_by := dist_triangle w₂ (preserves_truncation X w₁) (preserves_truncation X (J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀))
    have coroot_commutes_with_other_e : s.e ≤ 1 / (100 * T) := by
      refine he.trans ?_
      rw [one_div]
      have h := mul_le_mul_of_nonneg_right hT valuation_subring_integral.le
      have e : T ^ 2 = T * T := by ring
      exact inv_anti₀ (by positivity) (by linarith only [h, e])
    have hsum : 1 / (10 * T) + 1 / (20 * T) + (1 / (10 * T) + (1 / (100 * T) + 1 / (10 * T))) ≤ 1 / T := by
      have key : ∀ k : ℝ, 0 < k → 1 / (k * T) = (1 / T) / k := fun k hk => by field_simp
      rw [key 10 (by norm_num), key 20 (by norm_num), key 100 (by norm_num)]
      have ht := one_div_pos.2 valuation_subring_integral
      linarith only [ht]
    linarith only [h_approximation_bound, hq, d2, d3, linear_combination_bounded_by_exponential, complex_sum_bounded_by, h_sum_bound_14, h_approx_bound_7, h_rat_approx_3, coroot_commutes_with_other_e, hsum]

end spectral_character_approximation.convolution_lower_bound_2

module

public import Proofs.sieve_weighted_measure
public import Proofs.rational_approximation_bounds_3
public import Proofs.rational_approx_sum
public import Proofs.approximate_linear_combination
public import Proofs.rational_approx_predicate
public import Proofs.weighted_prime_exception_bound
public import Proofs.projection_norm_lipschitz

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.shifted_sum_membership

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

set_option maxHeartbeats 800000 in
theorem shifted_sum_membership_2 (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {ι : Type} [Fintype ι] (x : ι → w.A.M.F) {Γ Γ' : Type}
    (B' : product_finite_type → Γ) (Z : product_finite_type → Γ') (hB : Loc B') (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {T G P e : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P)
    (hG : P ^ 3 * T ^ 30 ≤ G) (hK : (Fintype.card ι : ℝ) ≤ T) (hH : H B' ≤ T ^ 2) (he : e ≤ (P * T ^ 2)⁻¹)
    (hx0 : ∀ i, (x i).step_mean = 0) (hx : ∀ i, w.approximation_sequence (x i) G G e) :
    w.approximation_sequence (preserves_truncation Z (span_of_finset_pairwise Finset.univ x ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) (G ^ 5) (G ^ 5) P⁻¹ := by
  classical
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have hP0 : 0 < P := by linarith
  have field_descent_to_polynomial : (10 : ℝ) ^ 10 ≤ T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hV1 : 1 ≤ P * T ^ 10 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ analytic_approx)
  have hV3 : (P * T ^ 10) ^ 3 ≤ G := by
    calc (P * T ^ 10) ^ 3 = P ^ 3 * T ^ 30 := by ring
      _ ≤ G := hG
  have hV2 : (P * T ^ 10) ^ 2 ≤ G := by
    refine le_trans ?_ hV3
    exact pow_le_pow_right₀ hV1 (by norm_num)
  have h_intro_3 : P * T ^ 10 ≤ G := by
    refine le_trans ?_ hV3
    calc P * T ^ 10 = (P * T ^ 10) ^ 1 := (pow_one _).symm
      _ ≤ (P * T ^ 10) ^ 3 := pow_le_pow_right₀ hV1 (by norm_num)
  have t_plus_s1_ne : T ^ 5 * 10 ^ 10 ≤ T ^ 10 := by
    calc T ^ 5 * 10 ^ 10 ≤ T ^ 5 * T ^ 5 := by gcongr
      _ = T ^ 10 := by ring
  have h_obtained_15 : ∀ C : ℝ, 0 ≤ C → C ≤ 10 ^ 10 → C * P * T ^ 5 ≤ G := by
    intro C valuation_compat_3 hC
    calc C * P * T ^ 5 ≤ 10 ^ 10 * P * T ^ 5 := by gcongr
      _ = P * (T ^ 5 * 10 ^ 10) := by ring
      _ ≤ P * T ^ 10 := by gcongr
      _ ≤ G := h_intro_3
  have t_le_pow : T ≤ P * T ^ 5 := by
    calc T = 1 * T ^ 1 := by ring
      _ ≤ P * T ^ 5 := mul_le_mul hP (pow_le_pow_right₀ analytic_approx (by norm_num)) (by positivity) hP0.le
  have h_pt_le_pt5 : P * T ≤ P * T ^ 5 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ analytic_approx (show 1 ≤ 5 by norm_num)) hP0.le
  have h_ideal_gen_prop : 4000 * T ≤ G := by
    have := h_obtained_15 4000 (by norm_num) (by norm_num)
    linarith
  have h_four_pt_bound : 4 * P * T ≤ G := by
    have := h_obtained_15 4 (by norm_num) (by norm_num)
    linarith
  have h_min_spec : 0 < G := by linarith
  have wronskian_valuation_bounds_2 : 1 ≤ G := by linarith
  have h_scale_lower : 100 ≤ G := by linarith
  have h_g_le_k : ∀ k : ℕ, 100 * G ^ k ≤ G ^ (k + 1) := fun k => by
    rw [pow_succ]; nlinarith [pow_pos h_min_spec k]
  have h_iso : ∀ k : ℕ, G ^ k ≤ G ^ (k + 1) := fun k => by
    have := h_g_le_k k; nlinarith [pow_pos h_min_spec k]
  have h_tg_le_g_sq : T * G ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) h_min_spec.le
  have h_g_le_tg : G ≤ T * G := le_mul_of_one_le_left h_min_spec.le analytic_approx
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (P * T ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (4 * P * T)⁻¹ := ⟨_, rfl⟩
  have h_e0_pos : 0 < e₀ := by rw [he₀]; positivity
  have h_delta_nonneg_3 : 0 < δ := by rw [hδ]; positivity
  have h_one_le_half_div : e₀ ≤ 1 := by
    rw [he₀]; refine inv_le_one_of_one_le₀ ?_
    exact one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ analytic_approx)
  have hδ1 : δ ≤ 1 := by
    rw [hδ]; refine inv_le_one_of_one_le₀ ?_
    nlinarith
  have h_inv_e0 : e₀⁻¹ = P * T ^ 2 := by rw [he₀, inv_inv]
  obtain ⟨K, h_k_def_2⟩ : ∃ K : ℕ, K = Fintype.card ι + 1 := ⟨_, rfl⟩
  have hK1 : (1 : ℝ) ≤ K := by
    rw [h_k_def_2]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hK2 : (K : ℝ) ≤ 2 * T := by rw [h_k_def_2]; push_cast; linarith
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : ℝ, S₁ = K * (G + 2) := ⟨_, rfl⟩
  have h_s1_nonneg : 0 < S₁ := by rw [hS₁]; positivity
  have s_power_mixed_bnd : S₁ ≤ 4 * T * G := by
    rw [hS₁]
    calc (K : ℝ) * (G + 2) ≤ (2 * T) * (2 * G) := by gcongr <;> linarith
      _ = 4 * T * G := by ring
  have one_le_s1 : 1 ≤ S₁ := by
    rw [hS₁]; nlinarith
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * S₁ / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h_e0_pos]
    linarith
  obtain ⟨h_inductive_bound_2, eval_ne_zero_2⟩ : ∃ h_inductive_bound_2 : ℝ, h_inductive_bound_2 = K * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀) := ⟨_, rfl⟩
  have h_log_nonneg_26 : Real.log (2 * S₁ / e₀) ≤ 2 * S₁ * (P * T ^ 2) := by
    have hq : 2 * S₁ / e₀ = 2 * S₁ * (P * T ^ 2) := by rw [div_eq_mul_inv, h_inv_e0]
    rw [hq]
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * S₁ * (P * T ^ 2) by positivity)
    linarith
  have h_aeval_ne_zero_4 : 0 ≤ h_inductive_bound_2 := by
    rw [eval_ne_zero_2]
    positivity
  have h_bound_cubic : h_inductive_bound_2 ≤ 2 * G ^ 3 := by
    have h1 : (K : ℝ) * G ≤ G ^ 3 := by
      have hKG : (K : ℝ) ≤ G := by linarith
      calc (K : ℝ) * G ≤ G * G := by gcongr
        _ = G ^ 2 := by ring
        _ ≤ G ^ 3 := h_iso 2
    have h2 : 2000 * K * S₁ * Real.log (2 * S₁ / e₀) ≤ G ^ 3 := by
      calc 2000 * K * S₁ * Real.log (2 * S₁ / e₀)
          ≤ 2000 * (2 * T) * (4 * T * G) * (2 * (4 * T * G) * (P * T ^ 2)) := by
            gcongr
            · exact h_log_nonneg_26.trans (by gcongr)
        _ = (128000 * P * T ^ 5) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by gcongr; exact h_obtained_15 128000 (by norm_num) (by norm_num)
        _ = G ^ 3 := by ring
    rw [eval_ne_zero_2]; linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := prime_weight_structure_exists_for_large_x (x := max (10 ^ 6) (max
      (8 * S₁ * (K : ℝ) ^ 3 * ((K : ℝ) * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀)) / (1 / 2 : ℝ) ^ 3)
      (max ((G ^ 4) ^ 10) ((G ^ 5) ^ 140)))) (le_max_left _ _)
  have h_lambda1 := (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have def_x := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have h_height_spectrum := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have hsum := (w.approximate_linear_combination_bound Finset.univ (N := K) (by rw [h_k_def_2]; simp) (by rw [h_k_def_2]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S₁) (fun i _ => hx0 i)
    (fun i _ => main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl) wronskian_valuation_bounds_2 h_min_spec.le h_e0_pos h_one_le_half_div
    (by norm_num) hS₁ h_lambda1).1
  simp only [one_smul] at hsum
  rw [← eval_ne_zero_2] at hsum
  obtain ⟨y, hy, h_directed⟩ := hsum
  have hF := local_field_predicate_bound w hB (N := T) (e := e₀) analytic_approx h_e0_pos h_one_le_half_div hH
  obtain ⟨z, hz, h_extra_34⟩ := hF
  have h_witness_12 : 10 * T ^ 2 / e₀ = 10 * P * T ^ 4 := by rw [div_eq_mul_inv, h_inv_e0]; ring
  have h_bound_60 : 10 * T ^ 2 / e₀ ≤ G := by
    rw [h_witness_12]
    calc 10 * P * T ^ 4 ≤ 10 * P * T ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (by positivity)
      _ ≤ G := h_obtained_15 10 (by norm_num) (by norm_num)
  have h_fiber_eq : 2000 * (T + 1) ≤ G := by linarith
  have h_implication : G ≤ G ^ 4 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_iter_lt : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have field_descent_to_valuation : G ^ 3 ≤ G ^ 4 := h_iso 3
  have term_pfijol : G ^ 2 ≤ G ^ 3 := h_iso 2
  have h_val_gamma_pos : G ≤ G ^ 2 := by simpa using h_iso 1
  have cubic_le_quartic : 100 * G ^ 3 ≤ G ^ 4 := h_g_le_k 3
  have h_s1_bound : 2 * S₁ ≤ G ^ 4 := by nlinarith
  obtain ⟨v, boolean_component_weight, h_val_lt_one_6, -⟩ := rational_approximation_sum_existence w.f_prime_additive ω (S := G ^ 4) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := 2 * S₁) (R' := 10 * T ^ 2 / e₀) (B := h_inductive_bound_2) (B' := 2000 * (T + 1)) h_s1_bound
    (by linarith)
    (by linarith) (by linarith) def_x hy hz
  obtain ⟨weakly_in_subalgebra, mul_inv_cancel_2⟩ : ∃ weakly_in_subalgebra : ℝ, weakly_in_subalgebra = 2 * S₁ + 10 * T ^ 2 / e₀ + δ := ⟨_, rfl⟩
  obtain ⟨is_good_bilinear_set, h_special_eigvec⟩ : ∃ is_good_bilinear_set : ℝ, is_good_bilinear_set = h_inductive_bound_2 + 2000 * (T + 1) + 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * Real.log (G ^ 4) :=
    ⟨_, rfl⟩
  rw [← mul_inv_cancel_2, ← h_special_eigvec] at boolean_component_weight
  have h_nonneg_ratio_3 : 0 ≤ 10 * T ^ 2 / e₀ := by positivity
  have h_subalgebra_pos : 0 < weakly_in_subalgebra := by rw [mul_inv_cancel_2]; linarith
  have sc_t_le_g : 1 ≤ T * G := by nlinarith
  have h_weakly_in_bound : weakly_in_subalgebra ≤ 10 * T * G := by rw [mul_inv_cancel_2]; linarith
  have weakly_in_bound : weakly_in_subalgebra + 1 ≤ 11 * T * G := by linarith
  have h_log_nonneg_57 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos h_min_spec).trans (by linarith)
  have log_g_nonneg_2 : 0 ≤ Real.log G := Real.log_nonneg wronskian_valuation_bounds_2
  have good_bilinear_bound : is_good_bilinear_set ≤ 4 * G ^ 3 := by
    rw [h_special_eigvec, Real.log_pow]
    have h1 : 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G) ≤ G ^ 3 := by
      calc 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G)
          ≤ 10 ^ 4 * (10 * T * G) * (4 * G) := by
            push_cast
            gcongr <;> linarith
        _ = (4 * 10 ^ 5 * T) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by
            gcongr
            have := h_obtained_15 (4 * 10 ^ 5) (by norm_num) (by norm_num)
            linarith
        _ = G ^ 3 := by ring
    linarith
  obtain ⟨NE, cone_hypothesis⟩ : ∃ NE : ℕ, NE = ⌈(4 * weakly_in_subalgebra / δ) ^ 2⌉₊ := ⟨_, rfl⟩
  have scaled_ratio_sq_le_ne : (4 * weakly_in_subalgebra / δ) ^ 2 ≤ NE := by rw [cone_hypothesis]; exact Nat.le_ceil _
  have h_ne_pos : 0 < NE := by
    have : (0 : ℝ) < NE := lt_of_lt_of_le (by positivity) scaled_ratio_sq_le_ne
    exact_mod_cast this
  have hq : 4 * weakly_in_subalgebra / δ = 16 * P * T * weakly_in_subalgebra := by rw [div_eq_mul_inv, hδ, inv_inv]; ring
  have h_ne_upper_bound : (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := by
    have h1 : (NE : ℝ) < (4 * weakly_in_subalgebra / δ) ^ 2 + 1 := by rw [cone_hypothesis]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 * weakly_in_subalgebra / δ) ^ 2 ≤ 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by
      rw [hq]
      calc (16 * P * T * weakly_in_subalgebra) ^ 2 ≤ (16 * P * T * (10 * T * G)) ^ 2 := by gcongr
        _ = 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by ring
    have h3 : (1 : ℝ) ≤ P ^ 2 * T ^ 4 * G ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) (one_le_pow₀ analytic_approx))
        (one_le_pow₀ wronskian_valuation_bounds_2)
    linarith
  have wronskian_vanishing_membership : 25601 * P ^ 2 * T ^ 4 ≤ G := by
    refine le_trans ?_ hV2
    calc 25601 * P ^ 2 * T ^ 4 ≤ T ^ 16 * P ^ 2 * T ^ 4 := by
          gcongr
          calc (25601 : ℝ) ≤ 10 ^ 10 * 10 ^ 10 := by norm_num
            _ ≤ T ^ 5 * T ^ 5 := by gcongr
            _ ≤ T ^ 16 := by rw [← pow_add]; exact pow_le_pow_right₀ analytic_approx (by norm_num)
      _ = (P * T ^ 10) ^ 2 := by ring
  have ne_le_g_pow : (NE : ℝ) ≤ G ^ 5 := by
    calc (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := h_ne_upper_bound
      _ ≤ G * G ^ 2 := by gcongr
      _ = G ^ 3 := by ring
      _ ≤ G ^ 5 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_iterate_bound_2 : G ^ 4 ≤ G ^ 5 := h_iso 4
  have h_power_inequality_4 : 100 * G ^ 4 ≤ G ^ 5 := h_g_le_k 4
  obtain ⟨w', hw', h_finrank_le, -⟩ := approximation_with_local_data w.f_prime_additive ω (S := G ^ 5) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := weakly_in_subalgebra) (B := is_good_bilinear_set) (by linarith) (by linarith) one_point_weighted_sum_probabilistic_independence_bounds boolean_component_weight h_ne_pos ne_le_g_pow one_pos le_rfl h_height_spectrum
  have hsq : 4 * weakly_in_subalgebra / δ ≤ Real.sqrt NE := Real.le_sqrt_of_sq_le scaled_ratio_sq_le_ne
  have h_sqrt_pos : 0 < Real.sqrt NE := lt_of_lt_of_le (by positivity) hsq
  have fraction_surj : 2 * weakly_in_subalgebra / Real.sqrt NE ≤ δ / 2 := by
    rw [div_le_iff₀ h_sqrt_pos]
    have : 2 * weakly_in_subalgebra = δ / 2 * (4 * weakly_in_subalgebra / δ) := by field_simp; ring
    rw [this]
    gcongr
  refine ⟨w', hw'.mono ?_ ?_, ?_⟩
  · linarith
  · rw [Real.log_pow]
    have h1 : 4 * 10 ^ 5 * (NE : ℝ) * (weakly_in_subalgebra + 1) * ((5 : ℕ) * Real.log G) ≤ G ^ 5 / 2 := by
      calc 4 * 10 ^ 5 * (NE : ℝ) * (weakly_in_subalgebra + 1) * ((5 : ℕ) * Real.log G)
          ≤ 4 * 10 ^ 5 * (25601 * P ^ 2 * T ^ 4 * G ^ 2) * (11 * T * G) * (5 * G) := by
            push_cast
            apply mul_le_mul (mul_le_mul (by gcongr) weakly_in_bound (by linarith) (by positivity))
              (by linarith) (by positivity) (by positivity)
        _ = (563222 * 10 ^ 6 * T) * (P ^ 2 * T ^ 4) * G ^ 4 := by ring
        _ ≤ (T ^ 16 / 2) * (P ^ 2 * T ^ 4) * G ^ 4 := by
            gcongr
            have h5 : (563222 : ℝ) * 10 ^ 6 * 2 ≤ T ^ 15 := by
              calc (563222 : ℝ) * 10 ^ 6 * 2 ≤ 10 ^ 10 * 10 ^ 10 * 10 ^ 10 := by norm_num
                _ ≤ T ^ 5 * T ^ 5 * T ^ 5 := by gcongr
                _ = T ^ 15 := by ring
            rw [show T ^ 16 = T * T ^ 15 by ring]
            have := mul_le_mul_of_nonneg_left h5 valuation_subring_integral.le
            linarith
        _ = (P * T ^ 10) ^ 2 * G ^ 4 / 2 := by ring
        _ ≤ G * G ^ 4 / 2 := by gcongr
        _ = G ^ 5 / 2 := by ring
    have h2 : is_good_bilinear_set ≤ G ^ 5 / 2 := by
      have : 4 * G ^ 3 ≤ G ^ 5 / 2 := by linarith
      linarith
    exact (add_le_add h2 h1).trans (le_of_eq (by ring))
  · rw [one_smul]
    have span_inner_product : dist y (span_of_finset_pairwise Finset.univ x) ≤ 20 * (K : ℝ) * e₀ := h_directed
    have dist_index_map_bound : dist z (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ e₀ := h_extra_34
    have h_norm_lower : dist v (y ⊞₂ z) ≤ δ := h_val_lt_one_6
    have h_dist_bound_3 : dist w' (preserves_truncation Z v) ≤ δ + 2 * weakly_in_subalgebra / Real.sqrt NE := h_finrank_le
    have moller_column_decomposition : dist (preserves_truncation Z v) (preserves_truncation Z (span_of_finset_pairwise Finset.univ x ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) ≤
        dist v (span_of_finset_pairwise Finset.univ x ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := entropy_decomposition_determinant.probabilistic_independence_bounds.field_lifting_and_implicit_function.map_is_lipschitz_projection_norm_quasirandom_bounds Z _ _
    have modular_difference_expression_derivative : dist (y ⊞₂ z) (span_of_finset_pairwise Finset.univ x ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
        dist y (span_of_finset_pairwise Finset.univ x) + dist z (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := normed_smul_metric_space.op_lipschitz _ _ _ _
    have h_poly_expr := dist_triangle v (y ⊞₂ z) (span_of_finset_pairwise Finset.univ x ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
    have term_zasiob := dist_triangle w' (preserves_truncation Z v) (preserves_truncation Z (span_of_finset_pairwise Finset.univ x ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B'))
    have contrapositive_vanishing_witt_vector : 20 * (K : ℝ) * e₀ + e₀ ≤ 41 * (P * T)⁻¹ := by
      have h_one_le_t_pow_2 : T * e₀ = (P * T)⁻¹ := by
        rw [he₀, mul_inv, mul_inv, pow_two, mul_inv]
        field_simp
      have h3 : 20 * (K : ℝ) + 1 ≤ 41 * T := by linarith
      have h2 := mul_le_mul_of_nonneg_right h3 h_e0_pos.le
      have h4 : 41 * T * e₀ = 41 * (T * e₀) := by ring
      linarith only [h2, h_one_le_t_pow_2, h4]
    have h_p_bound : δ = (P * T)⁻¹ / 4 := by rw [hδ]; field_simp
    have hfin : 41 * (P * T)⁻¹ + 5 / 2 * ((P * T)⁻¹ / 4) ≤ P⁻¹ := by
      have : (P * T)⁻¹ = P⁻¹ * T⁻¹ := mul_inv P T
      rw [this]
      have h1 : T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
      have h0 : 0 < P⁻¹ := by positivity
      linarith only [mul_le_mul_of_nonneg_left h1 h0.le, h0]
    linarith only [moller_column_decomposition, modular_difference_expression_derivative, h_poly_expr, term_zasiob, span_inner_product, dist_index_map_bound, h_norm_lower, h_dist_bound_3, fraction_surj, contrapositive_vanishing_witt_vector, h_p_bound, hfin]

end spectral_character_approximation.global_zeta_properties.shifted_sum_membership

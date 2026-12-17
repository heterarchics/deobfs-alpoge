module
public import Proofs.additive_combination_sieve
public import Proofs.rational_approx_predicate
public import Proofs.convex_sum_pairing_bounds
public import Proofs.projection_orth_decomp

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem analytic_inequality_bound_additive_combinatorics_sieve {N T ε : ℝ} (hN : 1 ≤ N) (hT : 0 ≤ T) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) :
    0 ≤ N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε) ∧
      2 * (N * (2000 * (√T + 1 + 1)) + N * 2000 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) *
        Real.log (2 * (N * (10 * (√T + 1) ^ 2 / ε + 2)) / ε)) ≤
      10 ^ 6 * N ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  have h_mul_le_26 : 0 ≤ √T := Real.sqrt_nonneg T
  have sqrt_sq_eq : √T ^ 2 = T := Real.sq_sqrt hT
  set Λ : ℝ := Real.log (100 * N * (T + 1) / ε ^ 2) with hΛ
  set R : ℝ := 10 * (√T + 1) ^ 2 / ε with hR
  have analytic_approx : 1 ≤ T + 1 := by linarith
  have h_eps_sq_pos : 0 < ε ^ 2 := by positivity
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have h_meet_step : 1 ≤ N * (T + 1) := one_le_mul_of_one_le_of_one_le hN analytic_approx
  have beta_t_bound : 100 ≤ 100 * N * (T + 1) / ε ^ 2 := by
    rw [le_div_iff₀ h_eps_sq_pos]
    nlinarith
  have one_le_lambda : 1 ≤ Λ := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 1 ≤ 100 * N * (T + 1) / ε ^ 2 := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Λ := Real.log_le_log (Real.exp_pos 1) this
  have h_pow_le_sq : (√T + 1) ^ 2 ≤ 2 * (T + 1) := by nlinarith [sq_nonneg (√T - 1)]
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ hε]
    nlinarith
  have h_eventually_bound_2 : R ≤ 20 * (T + 1) / ε := by
    rw [hR]
    apply div_le_div_of_nonneg_right _ hε.le
    linarith
  have h_two_pow_bound : (2 : ℝ) ≤ 2 * (T + 1) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have h_pos_n : (0 : ℝ) < N := by linarith
  have valuation_compat : R + 2 ≤ 22 * (T + 1) / ε := by
    have : 22 * (T + 1) / ε = 20 * (T + 1) / ε + 2 * (T + 1) / ε := by ring
    linarith
  have h_s_le_bound : N * (R + 2) ≤ 22 * N * (T + 1) / ε := by
    calc N * (R + 2) ≤ N * (22 * (T + 1) / ε) := mul_le_mul_of_nonneg_left valuation_compat h_pos_n.le
      _ = 22 * N * (T + 1) / ε := by ring
  have h_u_pos : 0 < N * (R + 2) := mul_pos h_pos_n (by linarith)
  have hS1 : (1 : ℝ) ≤ 2 * (N * (R + 2)) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have h_log_nonneg_59 : 0 ≤ Real.log (2 * (N * (R + 2)) / ε) := Real.log_nonneg hS1
  have h_log_finrank_le : Real.log (2 * (N * (R + 2)) / ε) ≤ Λ := by
    apply Real.log_le_log (by linarith)
    calc 2 * (N * (R + 2)) / ε ≤ 2 * (22 * N * (T + 1) / ε) / ε := by
          apply div_le_div_of_nonneg_right _ hε.le
          linarith
      _ = 44 * N * (T + 1) / ε ^ 2 := by
          field_simp
          ring
      _ ≤ 100 * N * (T + 1) / ε ^ 2 := by
          apply div_le_div_of_nonneg_right _ h_eps_sq_pos.le
          nlinarith
  have h_log_height_nonneg_2 : 0 ≤ N ^ 2 * (T + 1) / ε * Λ := mul_nonneg (by positivity) (by linarith)
  have h_val_equiv : N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
      44000 * (N ^ 2 * (T + 1) / ε * Λ) := by
    calc N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) ≤
          N * 2000 * (22 * N * (T + 1) / ε) * Λ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h_s_le_bound (by positivity)) h_log_finrank_le h_log_nonneg_59 (by positivity)
      _ = 44000 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
  have hK0 : 0 ≤ N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) :=
    mul_nonneg (mul_nonneg (by positivity) h_u_pos.le) h_log_nonneg_59
  have h_sum_bound_24 : √T ≤ T + 1 := by nlinarith [sq_nonneg (√T - 1)]
  have h_sign_map : N * (T + 1) ≤ N ^ 2 * (T + 1) / ε * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    have h4 : N * (T + 1) * ε ≤ N * (T + 1) := by nlinarith
    have nat_in_lambda : 1 ≤ N * Λ := one_le_mul_of_one_le_of_one_le hN one_le_lambda
    have h5 : N * (T + 1) ≤ N ^ 2 * (T + 1) * Λ := by
      calc N * (T + 1) = N * (T + 1) * 1 := by ring
        _ ≤ N * (T + 1) * (N * Λ) := mul_le_mul_of_nonneg_left nat_in_lambda (mul_nonneg (by linarith) (by linarith))
        _ = N ^ 2 * (T + 1) * Λ := by ring
    linarith
  have h3 : N * √T ≤ N * (T + 1) := mul_le_mul_of_nonneg_left h_sum_bound_24 h_pos_n.le
  have n_bound_inequality : N * (2000 * (√T + 1 + 1)) ≤ 6000 * (N ^ 2 * (T + 1) / ε * Λ) := by nlinarith
  have h_vanishing_2 : 0 ≤ N * (2000 * (√T + 1 + 1)) := by positivity
  constructor
  · linarith
  · have : 10 ^ 6 * N ^ 2 * (T + 1) / ε * Λ = 10 ^ 6 * (N ^ 2 * (T + 1) / ε * Λ) := by ring
    rw [this]
    linarith

theorem averaged_lower_bound (w : main_construction_data_additive_combinatorics_sieve) {ℓ : Nat.Primes} (n : w.A.X ℓ) (hn : (w.A.pl ℓ).lub_value n = 0) {N : ℕ} {Γ : Type}
    [Fintype Γ] (Y : Fin N → product_finite_type → Γ) (hY : uniform_random_variable fun ω j => Y j ω) {θ T ε : ℝ} (hT : 0 ≤ T)
    (hcard : Real.log (Fintype.card Γ) ≤ T) (hε : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1)
    (hθ : ∀ j, θ ≤ (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Y j)) n) :
    N * θ ≤ (√(N * T) + 10 * N * ε) * dist n filtration_data_field_galois_approximation.o +
      10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨h_obtained_3, h_ae_linear⟩ := indep_pi_iff.mp hY
  have h_local_analytic_frac : ∀ j, Loc (Y j) := fun j => (h_obtained_3 j).1
  have h_truncation_submodule : ∀ j, H (Y j) = Real.log (Fintype.card Γ) := fun j => (h_obtained_3 j).H
  have h_def_eq_2 : H (fun ω j => Y j ω) = N * Real.log (Fintype.card Γ) := by
    rw [hY.H, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [Real.log_pow]
  have h_mul_le_26 : 0 ≤ √T := Real.sqrt_nonneg T
  have sqrt_sq_eq : √T ^ 2 = T := Real.sq_sqrt hT
  set T₀ : ℝ := √T + 1 with hT₀
  set R : ℝ := 10 * T₀ ^ 2 / ε with r_def
  set B₀ : ℝ := 2000 * (T₀ + 1) with hB₀
  have h_iterate_lower_bound_3 : 1 ≤ T₀ := by linarith
  have hR1 : 1 ≤ R := by
    rw [r_def, le_div_iff₀ hε]
    nlinarith
  have hA : ∀ j ∈ (Finset.univ : Finset (Fin N)), w.approximation_sequence (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Y j)) R B₀ ε := by
    intro j _
    refine local_field_predicate_bound w (h_local_analytic_frac j) h_iterate_lower_bound_3 hε epsilon_minus_one_mem ?_
    rw [h_truncation_submodule j]
    nlinarith
  have hp0 : ∀ j ∈ (Finset.univ : Finset (Fin N)), (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Y j)).step_mean = 0 :=
    fun j _ => (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid (h_local_analytic_frac j))).1
  obtain ⟨v, eval_eq_value, h_val_lt_one_6, v_self_nonzero⟩ := rational_approximation_finset_field_galois_approximation w (Finset.univ : Finset (Fin N)) (N := N) (by simp)
    (fun j => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Y j)) hp0 (fun _ => B₀) (fun _ => ε) hA hε epsilon_minus_one_mem hR1 rfl rfl
  let ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A :=
    { supp := {ℓ}
      n := Function.update (fun mirror_pair_fn => (w.A.pl mirror_pair_fn).base_point 0) ℓ n
      lub_value := by
        intro mirror_pair_fn
        by_cases h : mirror_pair_fn = ℓ
        · subst h
          simpa using hn
        · rw [Function.update_of_ne h]
          exact ((w.A.pl mirror_pair_fn).g_lipschitz_and_bilinear_bound 0 0).2.1 }
  have hbs : ∀ y, field_element_sum ν y = Real.log ℓ * (w.A.pl ℓ).b y n := by
    intro y
    simp [field_element_sum, ν]
  have height_one_spectrum_of_maximal : weighted_log_distance ν = Real.log ℓ * dist n filtration_data_field_galois_approximation.o := by
    simp [weighted_log_distance, ν]
  have degree_weighted_log_eq : w.d.corrected_integral_def ν v = w.d.D v - Real.log ℓ * (w.A.pl ℓ).b v n := by
    simp [entropy_structure.corrected_integral_def, ν]
  have h1 := v_self_nonzero ν
  rw [degree_weighted_log_eq, height_one_spectrum_of_maximal] at h1
  simp only [hbs] at h1
  have hD := w.d.nonneg_D_when_N_zero eval_eq_value.fin
  have height_product_bound_height_invariance_and_dependence : span_of_finset_pairwise (Finset.univ : Finset (Fin N)) (fun j => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Y j)) =
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω j => Y j ω) := by
    rw [← scale_one_gives_second w.A.toadmissible_structure_entropy_decomposition_determinant h_ae_linear h_local_analytic_frac]
    unfold matrix_patch
    simp
  have hnb : norm_from_origin (span_of_finset_pairwise (Finset.univ : Finset (Fin N)) (fun j => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Y j))) ≤ √(N * T) := by
    rw [height_product_bound_height_invariance_and_dependence]
    have h2 := norm_sq_W_eq_H (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hY.1
    rw [h_def_eq_2] at h2
    rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _), h2]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  have valuation_integrality_spectral_2 : (∑ i ∈ (Finset.univ : Finset (Fin N)), (fun _ => ε) i) + 4 * N * ε = 5 * N * ε := by
    simp
    ring
  rw [valuation_integrality_spectral_2] at h1 h_val_lt_one_6
  have hdn : 0 ≤ dist n filtration_data_field_galois_approximation.o := dist_nonneg
  have hbv : (w.A.pl ℓ).b v n ≤ (√(N * T) + 5 * N * ε) * dist n filtration_data_field_galois_approximation.o := by
    have hv1 : norm_from_origin v ≤ dist v (span_of_finset_pairwise (Finset.univ : Finset (Fin N)) (fun j => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Y j))) +
        norm_from_origin (span_of_finset_pairwise (Finset.univ : Finset (Fin N)) (fun j => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Y j))) := by
      simp only [normed_smul_metric_space.norm_from_origin]
      exact dist_triangle _ _ _
    calc (w.A.pl ℓ).b v n ≤ |(w.A.pl ℓ).b v n| := le_abs_self _
      _ ≤ norm_from_origin v.is_rat_of * dist n filtration_data_field_galois_approximation.o := (w.A.pl ℓ).bilinear_form_bounded_by_norm_times_distance v n
      _ ≤ norm_from_origin v * dist n filtration_data_field_galois_approximation.o := mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.le_R (submodule_index_one w.A) v) hdn
      _ ≤ (√(N * T) + 5 * N * ε) * dist n filtration_data_field_galois_approximation.o := by
        apply mul_le_mul_of_nonneg_right _ hdn
        linarith
  have hθs : N * θ ≤ ∑ j : Fin N, (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Y j)) n := by
    have := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => hθ j)
    simpa using this
  have height_bound_10 : (2 : ℝ) ≤ (ℓ : ℕ) := by exact_mod_cast ℓ.2.two_le
  have hL2 : Real.log 2 ≤ Real.log ℓ := Real.log_le_log (by norm_num) height_bound_10
  have h_log_two_nonneg : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h_pow_pos_7 : 0 < Real.log ℓ := by linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  set K : ℝ := N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / ε) with hK
  set index_type_sum_product : ℝ := ∑ j : Fin N, (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Y j)) n with h_exists_bound_2
  have hNB : (N : ℝ) * B₀ = 2000 * (N * (T₀ + 1)) := by
    rw [hB₀]
    ring
  have hS' : ∑ j : Fin N, Real.log ℓ * (w.A.pl ℓ).b (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (Y j)) n = Real.log ℓ * index_type_sum_product := by
    rw [h_exists_bound_2, Finset.mul_sum]
  have h_good_structure_bound := mul_le_mul_of_nonneg_left hbv h_pow_pos_7.le
  have h_closure_2 := mul_le_mul_of_nonneg_left hθs h_pow_pos_7.le
  have key : Real.log ℓ * (N * θ) ≤ (N * B₀ + K) +
      Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n filtration_data_field_galois_approximation.o) := by
    calc Real.log ℓ * (N * θ) ≤ Real.log ℓ * index_type_sum_product := h_closure_2
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n filtration_data_field_galois_approximation.o) + Real.log ℓ * (w.A.pl ℓ).b v n := by
        linarith
      _ ≤ N * B₀ + K + 5 * N * ε * (Real.log ℓ * dist n filtration_data_field_galois_approximation.o) +
          Real.log ℓ * ((√(N * T) + 5 * N * ε) * dist n filtration_data_field_galois_approximation.o) := by
        linarith
      _ = (N * B₀ + K) + Real.log ℓ * ((√(N * T) + 10 * N * ε) * dist n filtration_data_field_galois_approximation.o) := by
        ring
  have hX : N * θ - (√(N * T) + 10 * N * ε) * dist n filtration_data_field_galois_approximation.o ≤ (N * B₀ + K) / Real.log ℓ := by
    rw [le_div_iff₀ h_pow_pos_7]
    nlinarith
  have hc := analytic_inequality_bound_additive_combinatorics_sieve hN1 hT hε epsilon_minus_one_mem
  have h0 : 0 ≤ N * B₀ + K := by
    rw [hK, hB₀, r_def, hT₀]
    exact hc.1
  have hPi : 2 * (N * B₀ + K) ≤ 10 ^ 6 * (N : ℝ) ^ 2 * (T + 1) / ε * Real.log (100 * N * (T + 1) / ε ^ 2) := by
    rw [hK, hB₀, r_def, hT₀]
    exact hc.2
  have log_height_division_bound : (N * B₀ + K) / Real.log ℓ ≤ 2 * (N * B₀ + K) := by
    rw [div_le_iff₀ h_pow_pos_7]
    calc N * B₀ + K = (N * B₀ + K) * 1 := by ring
      _ ≤ (N * B₀ + K) * (2 * Real.log ℓ) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ = 2 * (N * B₀ + K) * Real.log ℓ := by ring
  linarith

end additive_combinatorics_sieve

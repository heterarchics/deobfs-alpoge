module

public import Proofs.predicate_height_bounds
public import Proofs.multi_point_approximation
public import Proofs.independent_concentration
public import Proofs.measure_concentration_bounds
public import Proofs.chernoff_mgf_bound
public import Proofs.rational_approximation_bounds_4
public import Proofs.sup_convolution_approximation
public import Proofs.riemann_sum_norm_bounds
public import Proofs.joint_measure_shifts
public import Proofs.step_function_lipschitz_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace matrix_word_data

variable {Γ : Type} [Fintype Γ]

private theorem mgf_bound_for_independent_sum {N : ℕ} {u : Fin N → w.A.M.F} {R D c s : ℝ} (hu : ∀ i, IsRat w.d (u i) R D)
    (hn : ∀ i, norm_from_origin (u i) ≤ c)
    (exp_integral_prod : ∫ t, Real.exp (s * t) ∂(span_of_finset_pairwise Finset.univ u).pushforward_measure = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).pushforward_measure)
    (hs : |s| * R ≤ 1) :
    ∫ t, Real.exp (s * t) ∂(span_of_finset_pairwise Finset.univ u).pushforward_measure ≤ Real.exp (N * (s ^ 2 * c ^ 2)) := by
  have hm := submodule_index_one w.A
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i, ∫ t, Real.exp (s * t) ∂(u i).pushforward_measure ≤ Real.exp (s ^ 2 * c ^ 2) := by
    intro i
    haveI := concentration_and_measure_bounds.is_probability_measure_of_unit_discriminant hm (u i)
    refine concentration_and_measure_bounds.chernoff_bound_mgf (concentration_and_measure_bounds.bounded_support_ae hm (hu i).range)
      (by rw [concentration_and_measure_bounds.integral_equals_mean]; exact (hu i).mean) ?_ hs
    rw [← step_function_structure_entropy_decomposition_determinant.second_moment_as_integral]
    exact pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (hn i) 2
  rw [exp_integral_prod]
  calc ∏ i, ∫ t, Real.exp (s * t) ∂(u i).pushforward_measure ≤ ∏ _i : Fin N, Real.exp (s ^ 2 * c ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun t => (Real.exp_pos _).le) fun i _ => house_one_le_one_house_function_and_theta_polynomials i
    _ = Real.exp (N * (s ^ 2 * c ^ 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]

set_option maxHeartbeats 800000 in
theorem diophantine_approximation_transfer_predicate_height_bounds {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) {y : approximation_data_field_sieve_construction w Γ} {R D o ν : ℝ} {N : ℕ}
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o) (hν : y_common_value y ≤ ν)
    (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    shift_invariance_bounds (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
      (N * D + S₁ ^ 5 * Real.log S) (Real.sqrt N * o + 1 / S₁) := by
  intro X₀ h_x_nonneg
  obtain ⟨X, hX, u, hu, hdu, norm_sq_eq_3, hrange, h_sieve_weight_2, hdist, exp_integral_prod⟩ := concentration_and_measure_bounds.nsmul_2 h N X₀ h_x_nonneg
  refine property_transfer_predicate_height_bounds _ X hX ?_ X₀ h_x_nonneg
  have hm := submodule_index_one w.A
  have hS := hr.s_lower_bound_2
  have hS₁ := hr.h_height_lower_bound_2
  have h_s1_le_s := hr.s_one_le_s
  have h_22 := hr.s1_pow_eight_le_s
  have h_s1_nonneg : 0 < S₁ := by linarith
  have h_log_le_7 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have log_s1_nonneg : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_s1_nonneg]
    linarith [Real.exp_one_lt_d9]
  set B := span_of_finset_pairwise Finset.univ u with b_def
  set Y := (approximation_data_field_sieve_construction.iInf_mem_x fun _ : Fin N => y).Y X
  rcases Nat.eq_zero_or_pos N with valuation_bound_submodule_2 | h_pos_n
  ·
    subst valuation_bound_submodule_2
    have hB0 : B = 0 := by simp [b_def, span_of_finset_pairwise]
    refine ⟨B, ?_, ?_⟩
    · rw [hB0]
      exact (IsRat.zero_2 w.f_prime_additive).mono (by simp) (by simp; positivity)
    · have := hdist
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul] at this ⊢
      have : (0 : ℝ) ≤ 1 / S₁ := by positivity
      linarith
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast h_pos_n
  have one_le_s1 : 1 ≤ S₁ := by linarith
  have s1_ne_zero : S₁ ≠ 0 := h_s1_nonneg.ne'
  have norm_sup_nonzero : (N : ℝ) ≠ 0 := by linarith
  have term_vyzblb : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn1
  have h_norm_sq_bound_9 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have r_nonneg : 0 ≤ R := (hu ⟨0, h_pos_n⟩).range.ball_radius_nonneg_probabilistic_independence_bounds_3 hm
  have h_o_nonneg : 0 ≤ o := le_trans dist_nonneg (hdu ⟨0, h_pos_n⟩)
  have affine_extension_pullback : R ≤ Real.sqrt N := le_trans (le_abs_self R) (Real.abs_le_sqrt hN)
  set c := ν + o with hc
  have hnc : ∀ i, norm_from_origin (u i) ≤ c := fun i => by have := norm_sq_eq_3 i; linarith
  have hc1 : 0 < c + 1 := by linarith
  have hpos : 0 < Real.sqrt N * (c + 1) := mul_pos (by linarith) hc1
  set s : ℝ := 1 / (Real.sqrt N * (c + 1)) with h_sigma_over_sqrt_m
  have hs0 : 0 < s := by rw [h_sigma_over_sqrt_m]; exact one_div_pos.2 hpos
  have h_rs_bound : s * R ≤ 1 := by
    rw [h_sigma_over_sqrt_m, div_mul_eq_mul_div, one_mul, div_le_one hpos]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.sqrt N by linarith) (show (0 : ℝ) ≤ c by linarith)]
  have hK : (N : ℝ) * (s ^ 2 * c ^ 2) ≤ 1 := by
    have h_family_bound : (N : ℝ) * s ^ 2 = 1 / (c + 1) ^ 2 := by
      have h_c1_ne_zero : c + 1 ≠ 0 := hc1.ne'
      rw [h_sigma_over_sqrt_m, div_pow, mul_pow, h_norm_sq_bound_9]
      field_simp
    calc (N : ℝ) * (s ^ 2 * c ^ 2) = c ^ 2 * (N * s ^ 2) := by ring
      _ = c ^ 2 / (c + 1) ^ 2 := by rw [h_family_bound]; ring
      _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
  have hp := mgf_bound_for_independent_sum hu hnc (exp_integral_prod s) (by rw [abs_of_pos hs0]; exact h_rs_bound)
  have hq := mgf_bound_for_independent_sum hu hnc (exp_integral_prod (-s)) (by rw [abs_neg, abs_of_pos hs0]; exact h_rs_bound)
  rw [neg_sq] at hq
  set T : ℝ := 9 * Real.sqrt N * (c + 1) * Real.log S₁ with ht_def
  have H_product_rule : 1 ≤ Real.sqrt N * (c + 1) * Real.log S₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le term_vyzblb (by linarith)) log_s1_nonneg
  have valuation_subring_integral : 0 ≤ T := by rw [ht_def]; linarith
  have h_mul_le_26 : s * T = 9 * Real.log S₁ := by
    rw [h_sigma_over_sqrt_m, ht_def, div_mul_eq_mul_div, one_mul, div_eq_iff hpos.ne']
    ring
  have equivariant_data := concentration_and_measure_bounds.concentration_inequality_concentration_and_measure_bounds hm hrange hs0 hp hq T.toNNReal
  rw [Real.coe_toNNReal _ valuation_subring_integral, h_mul_le_26] at equivariant_data
  have exp_log_pow_nine : Real.exp (9 * Real.log S₁) = S₁ ^ 9 := by
    rw [show (9 : ℝ) * Real.log S₁ = ((9 : ℕ) : ℝ) * Real.log S₁ by norm_num, Real.exp_nat_mul,
      Real.exp_log h_s1_nonneg]
  have h_one_le_pow_2 : Real.exp (N * (s ^ 2 * c ^ 2)) ≤ 3 :=
    le_trans (Real.exp_le_exp.2 hK) (by linarith [Real.exp_one_lt_d9])
  have h_reduction_bound : (N : ℝ) * R ≤ S₁ ^ 2 := by
    have := mul_le_mul hN₁ hR r_nonneg h_s1_nonneg.le
    rw [sq]
    exact this
  have second_chosen_bound : 0 ≤ (N : ℝ) * R := by positivity
  have h_field_proj : 0 < S₁ ^ 9 := pow_pos h_s1_nonneg 9
  set topologically_nilpotent_approx := T.toNNReal with nilpotent_approx_bound
  set ε := dist B (B.is_rat_trunc topologically_nilpotent_approx) with set_eps
  have hε2 : ε ^ 2 ≤ 6 / S₁ ^ 5 := by
    rw [Real.exp_neg, exp_log_pow_nine] at equivariant_data
    have hinv : 0 ≤ (S₁ ^ 9)⁻¹ := (inv_pos.2 h_field_proj).le
    calc ε ^ 2 ≤ (N * R) ^ 2 * (2 * Real.exp (N * (s ^ 2 * c ^ 2)) * (S₁ ^ 9)⁻¹) := equivariant_data
      _ ≤ (S₁ ^ 2) ^ 2 * (2 * 3 * (S₁ ^ 9)⁻¹) := by
          apply mul_le_mul (pow_le_pow_left₀ second_chosen_bound h_reduction_bound 2) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hinv
      _ = 6 / S₁ ^ 5 := by field_simp; ring
  have hε : ε ≤ 1 / (100 * S₁) := by
    have zero_character_bounded_denominator : 0 ≤ 1 / (100 * S₁) := (one_div_pos.2 (by linarith)).le
    have norm_inv_two_rat_le_one : 6 / S₁ ^ 5 ≤ (1 / (100 * S₁)) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos h_s1_nonneg 5) (by positivity)]
      have h3 : (6 * 10 ^ 4 : ℝ) ≤ S₁ ^ 3 := by
        have := le_self_pow₀ one_le_s1 (show 3 ≠ 0 by norm_num)
        linarith
      have h5 : S₁ ^ 5 = S₁ ^ 3 * S₁ ^ 2 := by ring
      rw [h5]
      nlinarith [mul_le_mul_of_nonneg_right h3 (pow_pos h_s1_nonneg 2).le]
    by_contra hlt
    push_neg at hlt
    have h₁ := mul_self_lt_mul_self zero_character_bounded_denominator hlt
    rw [← pow_two, ← pow_two] at h₁
    linarith
  obtain ⟨ω, hω⟩ := hr.leaf_x
  have hΛ : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hω
  have h_last_hyp_2 : D ≤ S := by
    rcases le_or_gt D 0 with hd | hd
    · linarith
    · have := mul_le_mul_of_nonneg_right hn1 hd.le
      linarith
  obtain ⟨v, boolean_component_weight, h_mu_prop, -⟩ := additive_combinatorics_sieve.rat_approx_finite_set w.f_prime_additive ω hS (le_refl (1 / S))
    (by rw [div_le_one (by linarith)]; linarith) Finset.univ (by simp; linarith)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => by linarith) (fun _ _ => h_last_hyp_2) hΛ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at boolean_component_weight
  have hz := IsRat.is_rat_trunc w.f_prime_additive boolean_component_weight topologically_nilpotent_approx
  have d2 : dist (v.is_rat_trunc topologically_nilpotent_approx) (B.is_rat_trunc topologically_nilpotent_approx) ≤ 1 / S := by
    have := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz topologically_nilpotent_approx).dist_le_mul v B
    simp only [NNReal.coe_one, one_mul] at this
    linarith
  have alg_hom_result : |(v.is_rat_trunc topologically_nilpotent_approx).step_mean| ≤ 1 / S + ε := by
    have h₁ := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm (v.is_rat_trunc topologically_nilpotent_approx) B
    rw [h_sieve_weight_2, sub_zero] at h₁
    have h₂ := dist_triangle (v.is_rat_trunc topologically_nilpotent_approx) (B.is_rat_trunc topologically_nilpotent_approx) B
    rw [dist_comm (B.is_rat_trunc topologically_nilpotent_approx) B] at h₂
    linarith
  have d1 : dist (v.is_rat_trunc topologically_nilpotent_approx).is_rat_of (v.is_rat_trunc topologically_nilpotent_approx) = |(v.is_rat_trunc topologically_nilpotent_approx).step_mean| := by
    rw [dist_comm]
    exact measure_minkowski_constructions.asymptotic_bounds_and_scaling.dist_eq_abs_val hm _
  have h_height_bound_6 : 100 * S₁ ≤ S := by
    have h₁ : 100 * S₁ ≤ S₁ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) h_s1_nonneg.le
    have h₂ : S₁ ^ 2 ≤ S₁ ^ 8 := pow_le_pow_right₀ one_le_s1 (by norm_num)
    linarith
  have h_inv_submult : 1 / S ≤ 1 / (100 * S₁) := one_div_le_one_div_of_le (by linarith) h_height_bound_6
  have h_j_bound_2 : 1 / (100 * S₁) ≤ 1 / S₁ / 100 := by rw [div_div, mul_comm]
  have h_diag_product : 1 / S₁ ≤ 1 := by rw [div_le_one h_s1_nonneg]; linarith
  refine ⟨(v.is_rat_trunc topologically_nilpotent_approx).is_rat_of, hz.mono ?_ ?_, ?_⟩
  · rw [nilpotent_approx_bound, Real.coe_toNNReal _ valuation_subring_integral, ht_def]
    linarith
  · have hb : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) ≤ S₁ ^ 5 := by
      have bound_product : (N : ℝ) * (N * R) ≤ S₁ * S₁ ^ 2 := mul_le_mul hN₁ h_reduction_bound second_chosen_bound h_s1_nonneg.le
      have h_s_le_w : S₁ ≤ S₁ ^ 3 := le_self_pow₀ one_le_s1 (by norm_num)
      have h₀ : S₁ * S₁ ^ 2 = S₁ ^ 3 := by ring
      have h₁ : (N : ℝ) * (N * R + 1) ≤ 2 * S₁ ^ 3 := by
        have h₈ : (N : ℝ) * (N * R + 1) = N * (N * R) + N := by ring
        linarith only [h₈, bound_product, h₀, h_s_le_w, hN₁]
      have hS2 : (4 * 10 ^ 5 : ℝ) ≤ S₁ ^ 2 := by
        have h₉ := le_self_pow₀ one_le_s1 (show 2 ≠ 0 by norm_num)
        linarith only [h₉, hS₁]
      have h₅ : S₁ ^ 5 = S₁ ^ 2 * S₁ ^ 3 := by ring
      have h₆ := mul_le_mul_of_nonneg_right hS2 (pow_pos h_s1_nonneg 3).le
      have h₇ : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) = 2 * 10 ^ 5 * (N * (N * R + 1)) := by ring
      rw [h₇, h₅]
      nlinarith only [h₁, h₆, pow_pos h_s1_nonneg 3]
    have h₁₀ := mul_le_mul_of_nonneg_right hb h_log_le_7
    linarith only [h₁₀]
  · have h₃ := dist_triangle4 (v.is_rat_trunc topologically_nilpotent_approx).is_rat_of (v.is_rat_trunc topologically_nilpotent_approx) (B.is_rat_trunc topologically_nilpotent_approx) B
    have h₄ := dist_triangle (v.is_rat_trunc topologically_nilpotent_approx).is_rat_of B Y
    rw [dist_comm (B.is_rat_trunc topologically_nilpotent_approx) B] at h₃
    linarith only [h₃, h₄, d1, d2, alg_hom_result, hε, h_inv_submult, h_j_bound_2, hdist, set_eps, (one_div_pos.2 h_s1_nonneg).le]

end matrix_word_data

end spectral_character_approximation

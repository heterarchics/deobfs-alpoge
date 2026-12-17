module
public import Proofs.large_sieve_bound_2
public import Proofs.sieve_weighted_indicator
public import Proofs.zmod_sieve_equidistribution
public import Proofs.sqrt_card_sum_bound
public import Proofs.union_measure_bounds
public import Proofs.cone_decomposition_validity
public import Proofs.perm_group_action_commutes
public import Proofs.coboundary_entropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.scale_normalization_moments

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

def normalize_scale_tau (sc : sieve_parameter_context) : sieve_parameter_context :=
  { sc with
    τ := sc.τ / sc.T
    tau_positive_2 := div_pos sc.tau_positive_2 (by linarith [sc.sc_T_lower_bound])
    tau_le_bound_2 := (div_le_self sc.tau_positive_2.le (by linarith [sc.sc_T_lower_bound])).trans sc.tau_le_bound_2 }

theorem main_moments_estimate {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q select_dimension : ℕ} [NeZero Q] [NeZero select_dimension]
    {s : ℕ → ℝ → ℝ≥0} (J : σ → w.field_sieve_data sc Q s) (ζ : structure_with_cell_distance_bound w sc select_dimension s)
    (h_valuation_nonneg_3 : (select_dimension : ℝ) * sc.T ^ 10 ≤ Q) (h_log_eq : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q) {ξ : approximation_data_field_sieve_construction w (∀ _ : σ, ZMod Q)}
    {yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {ε : ℝ}
    (h_approx_cond_14 : normalization_structure.approximation_condition_sieve_approximation sc (sc.τ / sc.T) ξ yp ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) {A δ : ℝ} (hA : 0 ≤ A)
    (hδ : 0 ≤ δ) {B : product_finite_type → σ → ZMod Q} {Z : product_finite_type → σ → ZMod select_dimension} (h_omega_bound_2 : uniform_random_variable fun o => (B o, Z o))
    (hP : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E →
      inner_product_form (yp P E) (kernel_quotient_path_construction (w.core P).W' B) ≤
        A * inner_product_form (Cone.cone_module_from_family (w.sys P h7) sc.n (fun _ => s) E) (kernel_quotient_path_construction (w.core P).W' B) +
          δ * norm_from_origin (kernel_quotient_path_construction (w.core P).W' B)) :
    inner_product_form (ξ.Y fun o => zmod_shift_add (B o) (Z o)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤
      (ε + δ + A * Real.sqrt (Fintype.card σ) / sc.T) * Real.sqrt (Fintype.card σ * Real.log Q) +
        1000 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  have h_log_nonneg_59 : 0 ≤ Real.log Q := Real.log_nonneg h_q_plus_one_bound
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_sum_bound_24 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt valuation_subring_integral.le
  have h_nonzero_action : (10 : ℝ) ≤ Real.sqrt sc.T := by
    have h := Real.sqrt_le_sqrt hT
    rwa [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hrp : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h_mul_le_26 : Real.sqrt sc.T ≤ sc.T / 10 := by nlinarith
  have hN : (Fintype.card σ : ℝ) ≤ Real.sqrt sc.T := hσ.trans hrp
  have hL : Real.log Q ≤ Real.sqrt sc.T := h_log_eq.trans hrp
  have h_bounded_2 : uniform_random_variable B := ((indep_pair_iff_probabilistic_independence_bounds_3 (E := B) (E' := Z)).1 h_omega_bound_2).1
  have h_degree_bound_10 : Loc B := h_bounded_2.1
  have hH : H B = Fintype.card σ * Real.log Q := by
    rw [entropy_eq_log_card_uniform h_bounded_2, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  have hHT : H B ≤ sc.T := by
    rw [hH, ← h_sum_bound_24]
    exact mul_le_mul hN hL h_log_nonneg_59 (Real.sqrt_nonneg _)
  have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) := norm_nonneg_normed_cone_structure_3 _
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) = Real.sqrt (Fintype.card σ * Real.log Q) := by
    have h2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ^ 2 = H B := norm_sq_W_eq_H h_degree_bound_10
    rw [← hH, ← h2, Real.sqrt_sq quadratic_form_real_part_nonnegativity]
  have height_product_bound_height_invariance_and_dependence : 10 * (normalize_scale_tau sc).Y ^ (normalize_scale_tau sc).n ≤ (normalize_scale_tau sc).τ * Q := by
    show 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q
    rw [div_mul_eq_mul_div, le_div_iff₀ valuation_subring_integral]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY valuation_subring_integral, mul_pos sc.tau_positive_2 q_pos_3]
  have hres : ∀ α, ∃ J' : w.field_sieve_data (normalize_scale_tau sc) Q s, J'.Y = (J α).Y := fun α =>
    main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (J α) rfl rfl rfl rfl le_rfl le_rfl le_rfl
      (div_le_self sc.tau_positive_2.le (by linarith)) height_product_bound_height_invariance_and_dependence
  choose J' hJ' using hres
  obtain ⟨X, hX⟩ : ∃ X : σ → product_finite_type → ZMod Q, X = fun α o => zmod_shift_add (B o) (Z o) α := ⟨_, rfl⟩
  have h_det_unit : uniform_random_variable fun o α => X α o := by
    have h := block_matrix_cone_estimates.main_variance_and_approximation_bounds.pairwise_independent_sum h_omega_bound_2 (fun z α => ((z α).val : ZMod Q))
    rw [hX]
    exact h
  have hq' : ∀ _α : σ, (Fintype.card σ : ℝ) * (10 * (normalize_scale_tau sc).Y ^ (normalize_scale_tau sc).n / Q) ≤ (normalize_scale_tau sc).τ / 4 := by
    intro _
    show (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q) ≤ sc.τ / sc.T / 4
    have h1 : 10 * sc.Y ^ sc.n / Q ≤ sc.τ / sc.T ^ 2 := by
      rw [div_le_div_iff₀ q_pos_3 (by positivity)]
      linarith
    have h2 : (Fintype.card σ : ℝ) * (sc.τ / sc.T ^ 2) ≤ sc.τ / sc.T / 4 := by
      rw [show sc.τ / sc.T / 4 = (sc.T / 4) * (sc.τ / sc.T ^ 2) by field_simp]
      exact mul_le_mul_of_nonneg_right (by linarith) (by have := sc.tau_positive_2; positivity)
    exact (mul_le_mul_of_nonneg_left h1 valuation_bound_submodule_2).trans h2
  have hN' : 10 * (Fintype.card σ : ℝ) ≤ (normalize_scale_tau sc).T := by
    show 10 * (Fintype.card σ : ℝ) ≤ sc.T
    linarith
  have h_delta_prime_bound : 0 ≤ (ε + δ) * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) := by positivity
  have key := spectral_character_approximation.jacobian_chart_compatibility_lifting.large_sieve_main_bound_zeta_approximation_and_discrepancy w (sc := normalize_scale_tau sc) (q := fun _ => Q) (s := fun _ => s) J' (B := X) h_det_unit hq'
    hN' h_degree_bound_10 hHT (ξ.Y fun o => zmod_shift_add (B o) (Z o)) hA h_delta_prime_bound ?_
  swap
  · refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (h_approx_cond_14 _ (by rw [hX] at h_det_unit; exact h_det_unit)) hε ?_
    intro P h_weighted_homog_sum h_bound_76 E trunc_error_bound sorted_enumeration_tail
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
    have hd : dist (w.A.field_map P (ξ.Y fun o => zmod_shift_add (B o) (Z o))) ((w.core P).core_morphism_map (yp P fun o α => E α o)) ≤ ε :=
      h_bound_76 (fun o α => E α o) trunc_error_bound fun α => by rw [hX] at sorted_enumeration_tail; exact sorted_enumeration_tail α
    have hyp := hP P h_weighted_homog_sum h7 (fun o α => E α o) trunc_error_bound
    have hrf : w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) = kernel_quotient_path_construction (w.A.res P) B := projection_commutes_with_local_section P h_degree_bound_10
    have h_remaining_assumption : norm_from_origin (kernel_quotient_path_construction (w.A.res P) B) = norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) := by
      rw [← hrf, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
    have h_det_norm_eq : norm_from_origin (kernel_quotient_path_construction (w.core P).W' B) = norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) := by
      have h1 : norm_from_origin (kernel_quotient_path_construction (w.core P).W' B) ^ 2 = H B := norm_sq_W_eq_H h_degree_bound_10
      have h2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ^ 2 = H B := norm_sq_W_eq_H h_degree_bound_10
      rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction (w.core P).W' B)), ← Real.sqrt_sq quadratic_form_real_part_nonnegativity, h1, h2]
    have imag_lower_bound : (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n s (E α)) =
        (w.core P).core_morphism_map (cone_module_from_family (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) := by
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7, cone_module_from_family, additive_combinatorics_sieve.core_linear_map]
    have hi1 : inner_product_form ((w.core P).core_morphism_map (yp P fun o α => E α o)) (kernel_quotient_path_construction (w.A.res P) B) =
        inner_product_form (yp P fun o α => E α o) (kernel_quotient_path_construction (w.core P).W' B) := by
      rw [← (w.core P).localized_construction h_degree_bound_10, ((w.core P).embedding_preserves_gram_and_norm _ _).1]
    have norm_inv_two_i_complex_le_one : inner_product_form (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n s (E α)) (kernel_quotient_path_construction (w.A.res P) B) =
        inner_product_form (cone_module_from_family (w.sys P h7) sc.n (fun _ => s) fun ω β => E β ω) (kernel_quotient_path_construction (w.core P).W' B) := by
      rw [imag_lower_bound, ← (w.core P).localized_construction h_degree_bound_10, ((w.core P).embedding_preserves_gram_and_norm _ _).1]
    have L := normed_smul_metric_space.inner_lipschitz_in_second_arg (kernel_quotient_path_construction (w.A.res P) B) (w.A.field_map P (ξ.Y fun o => zmod_shift_add (B o) (Z o)))
      ((w.core P).core_morphism_map (yp P fun o α => E α o))
    rw [normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction (w.A.res P) B), normed_smul_metric_space.inner_symm_normed_cone_structure (kernel_quotient_path_construction (w.A.res P) B)] at L
    have L' := sub_le_iff_le_add'.mp L
    rw [h_remaining_assumption] at L'
    have m := mul_le_mul_of_nonneg_left hd quadratic_form_real_part_nonnegativity
    show inner_product_form (w.A.field_map P (ξ.Y fun o => zmod_shift_add (B o) (Z o))) (kernel_quotient_path_construction (w.A.res P) B) ≤
      A * inner_product_form (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n s (E α)) (kernel_quotient_path_construction (w.A.res P) B) +
        (ε + δ) * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B)
    rw [norm_inv_two_i_complex_le_one]
    rw [hi1] at L'
    rw [h_det_norm_eq] at hyp
    nlinarith [L', hyp, m]
  have h_build_mf_eq : w.multi_sieve_apply J' X = w.multi_sieve_apply (q := fun _ => Q) (a := fun _ => s) J
      (fun α o => B o α + ((Z o α).val : ZMod Q)) := by
    simp only [main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, hJ', hX]
    rfl
  have log_height_bound_3 : Real.log Q ≤ sc.T / 2 := by linarith
  have hpp := block_matrix_cone_estimates.sqrt_card_bound_on_sum h_valuation_nonneg_3 log_height_bound_3 J ζ h_omega_bound_2
  rw [h_build_mf_eq] at key
  have hm := mul_le_mul_of_nonneg_left hpp hA
  have he : (normalize_scale_tau sc).e = sc.e := rfl
  have h_indep_family_2 : (normalize_scale_tau sc).T = sc.T := rfl
  rw [he, h_indep_family_2] at key
  rw [log_lead_exists] at key hm
  have log_height_division_bound : A * (Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q)) =
      A * Real.sqrt (Fintype.card σ) / sc.T * Real.sqrt (Fintype.card σ * Real.log Q) := by ring
  nlinarith [key, hm, log_height_division_bound]

end spectral_character_approximation.main_sieve_estimate.scale_normalization_moments

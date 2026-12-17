module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_cardinality_bounds
public import Proofs.sqrt_sum_estimates
public import Proofs.union_measure_bounds
public import Proofs.weighted_integral_cone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

namespace box_functional_squared_bounds

theorem smul_linear_box_functional_squared_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : approximation_data_field_sieve_construction w Γ) :
    y_common_value (approximation_data_field_sieve_construction.smul c y) = c * y_common_value y := by
  unfold y_common_value
  split_ifs with h
  · exact norm_smul_nnreal _ _
  · simp

theorem norm_nonneg_norm_and_weighted_sum_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] (y : approximation_data_field_sieve_construction w Γ) : 0 ≤ y_common_value y := by
  unfold y_common_value
  split_ifs
  · exact norm_nonneg_normed_cone_structure_3 _
  · exact le_refl _

theorem squared_upper_bound_box_functional_squared_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ x, w.field_sieve_data sc q (a x)) :
    y_common_value (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) ^ 2 ≤
      ∑ x, weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
  have he := sc.chain_edge_lengths_positive
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have r_nonneg : 0 ≤ ∑ x, weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) :=
    add_nonneg (Finset.sum_nonneg fun x _ => nonneg_additive_combinatorics_sieve_2 _ _ _)
      (mul_nonneg (Nat.cast_nonneg _) (by positivity))
  unfold y_common_value
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => h.choose o x).step_mean = 0 ∧
        stabilizer_of_coloring (fun o => h.choose o x) ((J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => h.choose o x) :=
      fun x => ⟨(J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.mean _ (hU x), (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := block_2 hI hx hx
    have hper : ∀ x, norm_from_origin ((J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => h.choose o x) ^ 2 ≤
        weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + 100 * sc.e * sc.T := fun x => by
      have h2 := (abs_le.mp (main_construction_data_additive_combinatorics_sieve.field_sieve_data.squared_norm_approx_error_bound w (J x) (hU x))).2
      change norm_from_origin ((J x).Y fun o => h.choose o x) ^ 2 ≤ _
      linarith
    show norm_from_origin (span_of_finset_pairwise Finset.univ fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, norm_from_origin ((J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + 100 * sc.e * sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simpa using r_nonneg

theorem box_functional_squared_upper_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q Q : ℕ} [NeZero q] [NeZero Q] {a : integral_section_main Φ β r → ℕ → ℝ → ℝ≥0} (J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc q (a x))
    (v : option_int_type) (X : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (hX : uniform_random_variable X) :
    norm_from_origin ((half_sum_def v Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X) ^ 2 ≤
      ∑ x, weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + (Fintype.card (integral_section_main Φ β r) : ℝ) * (100 * sc.e * sc.T) := by
  rw [← y_common_value_witness _ X hX]
  set P := approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with hP
  have hle : y_common_value (half_sum_def (β := β) v Q P) ≤ y_common_value P := by
    unfold half_sum_def
    rw [smul_linear_box_functional_squared_bounds]
    have h1 := sieve_equidistribution.transform_does_not_increase_complexity (q' := fun _ : integral_section_main Φ β r => Q) v (2 * r : ℝ≥0)
      (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) P)
    rw [smul_linear_box_functional_squared_bounds] at h1
    by_cases hρ : (total_step_count β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact norm_nonneg_norm_and_weighted_sum_bounds _
    · calc ((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) * y_common_value _ ≤ ((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) * ((total_step_count β r : ℝ≥0) * y_common_value P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = y_common_value P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc y_common_value (half_sum_def v Q P) ^ 2 ≤ y_common_value P ^ 2 := pow_le_pow_left₀ (norm_nonneg_norm_and_weighted_sum_bounds _) hle 2
    _ ≤ _ := squared_upper_bound_box_functional_squared_bounds J

theorem error_term_lower_bound {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) : 100 * sc.e * sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.chain_edge_lengths_positive
  have he : sc.e ≤ sc.T ^ (-20 : ℝ) := eval2_homogeneous_scaling_compatible_embedding_lifting.2.2
  have hsq : sc.T ^ (2 : ℝ) = sc.T * sc.T := by rw [Real.rpow_two, sq]
  have h1 : 100 * sc.e * sc.T ≤ sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) := by
    rw [hsq]
    have ha : sc.e * sc.T * 100 ≤ sc.e * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have hb : sc.e * (sc.T * sc.T) ≤ sc.T ^ (-20 : ℝ) * (sc.T * sc.T) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    nlinarith [ha, hb]
  have h2 : sc.T ^ (-20 : ℝ) * sc.T ^ (2 : ℝ) = sc.T ^ (-18 : ℝ) := by
    rw [← Real.rpow_add valuation_subring_integral]; norm_num
  have h3 : zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 6) * 2) := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  rw [h3]
  calc 100 * sc.e * sc.T ≤ sc.T ^ (-18 : ℝ) := h1.trans h2.le
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)

theorem sqrt_M_sieve_inequality {sc : sieve_parameter_context} {M : ℝ} (hT : 1 ≤ sc.T) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hs : Real.sqrt M ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have he1 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  calc zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt M ≤ zmod_equidistribution_main.sieve_decay_power sc 1 * sc.T ^ (1 / 2000 : ℝ) := mul_le_mul_of_nonneg_left hs he1
    _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by unfold zmod_equidistribution_main.sieve_decay_power; rw [Real.rpow_add valuation_subring_integral]
    _ ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

end box_functional_squared_bounds

def main_sieve_estimate_statement_main_variance_and_approximation_bounds : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q_one_2 Q₂ select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q_one_2] [NeZero Q₂] [NeZero select_dimension],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q₂ ≤ q_one_2 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    h_real_value ≤ Real.log integral_fixed_point_structure → Real.log integral_fixed_point_structure ≤ US → h_real_value ≤ Real.log q_one_2 → Real.log q_one_2 + 10 * Real.log sc.T ≤ US →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), ∀ J₂ : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc q_one_2 ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∀ (v : Fin 3) (A : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂) (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q)
          (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension), uniform_random_variable (fun o => (A o, (B' o, Z o))) →
          norm_from_origin ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o))) ^ 2 ≤ norm_from_origin ((half_sum_def (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y A) ^ 2 + C * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ)

theorem sqrt_sum_bound_by_sqrt_product : main_sieve_estimate_statement_main_variance_and_approximation_bounds := by
  obtain ⟨c₁, hK⟩ := weighted_average_construction_2.main_approximation_existence_weighted_average_construction
  refine ⟨max c₁ 729, 9, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q_one_2 Q₂ select_dimension _ _ _ _ _ hN hR bounded_section_degree term_cvlogn hY hQ₂ hl₁ hl₂ hl2 hypothesis_14_2
    J J₂ v A B' Z hU
  have eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have omega1_relation : (0 : ℝ) ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) := Nat.cast_nonneg _
  have h_approx_bound_15 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := sq_nonneg _
  have h_omega_bound_2 : uniform_random_variable fun o => (B' o, Z o) := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_snd_is_valid _ hU
  have hX : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) := by
    have h0 := pairwise_independent_sum (q := fun _ : integral_section_main Φ β r => Q) h_omega_bound_2 (fun d α => ((d α).val : ZMod Q))
    exact h0
  have bound_monotone_exponent := box_functional_squared_bounds.box_functional_squared_upper_bound J (some (three_point_finset v)) _ hX
  have scaled_error_lower_bound := mul_le_mul_of_nonneg_left (box_functional_squared_bounds.error_term_lower_bound eval2_homogeneous_scaling_compatible_embedding_lifting) omega1_relation
  have h_min_spec : 0 ≤ ∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)
      ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) := Finset.sum_nonneg fun _ _ => nonneg_additive_combinatorics_sieve_2 _ _ _
  suffices ideal_restriction_norm_bound : ∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)
      ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ≤
      norm_from_origin ((half_sum_def (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y A) ^ 2 +
        8 * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ) by
    have h_sub_ne_zero : (Fintype.card (integral_section_main Φ β r) : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 =
        zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ) := mul_comm _ _
    nlinarith [bound_monotone_exponent, scaled_error_lower_bound, ideal_restriction_norm_bound, h_sub_ne_zero]
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  · have hE : ∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)
        ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hE]
    positivity
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by
    have h1 := bilinear_form_and_sqrt_sum_estimates.at_least_one_bilinear_form_and_sqrt_sum_estimates hN
    unfold total_step_count
    exact_mod_cast le_trans h1 (Nat.le_add_right _ _)
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have h_log_nonneg_59 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  obtain ⟨h_approx_field, box_extension_bound⟩ := hK hN hR₁ hl2 (by linarith) J₂
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hR.env.t_upper_bound
  have iterated_tower_bounds_2 : 1 ≤ sc.T ^ 2 := one_le_pow₀ analytic_approx
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h_mem_t : 1 ≤ h * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le norm_le_one_2 iterated_tower_bounds_2
  have h_transpose_mul_inv : (Q : ℝ) ≤ Q₂ := by nlinarith [mul_le_mul_of_nonneg_right h_mem_t h_log_height_nonneg_2]
  have h_tau_2 : sc.τ * Q ≤ sc.τ * Q₂ := mul_le_mul_of_nonneg_left h_transpose_mul_inv sc.tau_positive_2.le
  have y_n_t_le_tau_q : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with h_strict_witness | h_strict_witness
    · have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by nlinarith
      have : 10 * sc.Y ^ sc.n * sc.T ≤ 10   * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left h_indep_family_2 (by positivity)
      linarith
    · have h1 : 10 * sc.Y ^ sc.n * sc.T < 0 := by nlinarith
      have h2 : 0 ≤ sc.τ * Q₂ := mul_nonneg sc.tau_positive_2.le (Nat.cast_nonneg _)
      linarith
  have h_clear_denom : Real.log q_one_2 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [hR.us_le_sc_bound]
  have hA : uniform_random_variable A := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_fst_is_valid _ hU
  have hl := bilinear_form_and_sqrt_sum_estimates.sqrt_sum_lower_bound_via_box_map hN eval2_homogeneous_scaling_compatible_embedding_lifting hR.env.size_le_t_pow J₂ h_approx_field box_extension_bound term_cvlogn y_n_t_le_tau_q h_clear_denom v A hA
  have h_delta_bound_3 : (total_step_count β r : ℝ) ≠ 0 := by positivity
  have hδ : (total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) / (total_step_count β r : ℝ) =
      zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by field_simp
  have h_pow_le_6 := box_functional_squared_bounds.sqrt_M_sieve_inequality analytic_approx hR.env.size_le_t_pow
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have h_div_le_self_2 : zmod_equidistribution_main.sieve_decay_power sc 5 / (total_step_count β r : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := div_le_self h_e_sq_le_iterate rho_cont_diff
  rw [hδ] at hl
  set G : ℝ := ∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)
      ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) with h_zero_2
  set M : ℝ := (Fintype.card (integral_section_main Φ β r) : ℝ) with matrix_def_proof
  set x₂ : ℝ := norm_from_origin ((half_sum_def (some (three_point_finset v)) Q₂ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J₂ x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y A) with hx₂
  have ha : Real.sqrt G - 2 * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ x₂ := by linarith
  have hs := bilinear_form_and_sqrt_sum_estimates.sq_sub_sq_ineq (Real.sqrt_nonneg G) (by positivity) ha
  rw [Real.sq_sqrt h_min_spec] at hs
  have hB : G ≤ Θ * M := bilinear_form_and_sqrt_sum_estimates.sum_upper_bound_by_theta hR J
  have h_cast_nonneg_4 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.ceiling_step_bound
  have hM1 : (1 : ℝ) ≤ M := by
    rw [matrix_def_proof]
    exact_mod_cast Fintype.card_pos
  have hsN : Real.sqrt G ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have mul_le_mul_scaled : Θ * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 :=
    bilinear_form_and_sqrt_sum_estimates.scaled_root_bound (le_max_right _ _) hR.env.theta_power_bound_5
  have h_pow_le_pow : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := by
    have := bilinear_form_and_sqrt_sum_estimates.scaled_root_bound (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact analytic_approx)
    simpa using this
  have v_le_bound_expr : 2 * Real.sqrt G * (2 * zmod_equidistribution_main.sieve_decay_power sc 5) ≤ 8 * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt G * (2 * zmod_equidistribution_main.sieve_decay_power sc 5) ≤ 2 * ((1 + Θ) * M) * (2 * zmod_equidistribution_main.sieve_decay_power sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : 2 * ((1 + Θ) * M) * (2 * zmod_equidistribution_main.sieve_decay_power sc 5) = 4 * M * (zmod_equidistribution_main.sieve_decay_power sc 5 + Θ * zmod_equidistribution_main.sieve_decay_power sc 5) := by ring
    have h5 : 4 * M * (zmod_equidistribution_main.sieve_decay_power sc 5 + Θ * zmod_equidistribution_main.sieve_decay_power sc 5) ≤ 4 * M * (2 * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have reduction_coordinate_height_dichotomy : 4 * M * (2 * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2) = 8 * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := by ring
    linarith
  linarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds

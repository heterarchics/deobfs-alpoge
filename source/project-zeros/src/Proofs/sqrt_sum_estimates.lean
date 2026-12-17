module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.locality_smoothed_measure
public import Proofs.zmod_sieve_equidistribution
public import Proofs.uniform_independence_norm
public import Proofs.counting_lower_bound
public import Proofs.norm_associativity_bounds
public import Proofs.equidistribution_scalar_mult
public import Proofs.sieve_equidistribution_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.bilinear_form_and_sqrt_sum_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

private theorem smul_linear_bilinear_form_and_sqrt_sum_estimates {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : approximation_data_field_sieve_construction w Γ) :
    y_common_value (approximation_data_field_sieve_construction.smul c y) = c * y_common_value y := by
  unfold y_common_value
  split_ifs with h
  · exact norm_smul_nnreal _ _
  · simp

private theorem nonneg_bilinear_form_and_sqrt_sum_estimates_2 {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] (y : approximation_data_field_sieve_construction w Γ) : 0 ≤ y_common_value y := by
  unfold y_common_value
  split_ifs
  · exact norm_nonneg_normed_cone_structure_3 _
  · exact le_refl _

private theorem squared_bound_bilinear_form_and_sqrt_sum_estimates {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ}
    [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, structure_with_cell_distance_bound w sc q (a x)) (hζ : ∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) :
    y_common_value (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction) ^ 2 ≤
      ∑ x, weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hT : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have r_nonneg : 0 ≤ ∑ x, weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T :=
    add_nonneg (Finset.sum_nonneg fun x _ => nonneg_additive_combinatorics_sieve_2 _ _ _) (div_nonneg (Nat.cast_nonneg _) hT.le)
  unfold y_common_value
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (indep_pi_iff (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((ζ x).toapproximation_data_field_sieve_construction.Y fun o => h.choose o x).step_mean = 0 ∧
        stabilizer_of_coloring (fun o => h.choose o x) ((ζ x).toapproximation_data_field_sieve_construction.Y fun o => h.choose o x) :=
      fun x => ⟨(ζ x).toapproximation_data_field_sieve_construction.mean _ (hU x), (ζ x).toapproximation_data_field_sieve_construction.fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := block_2 hI hx hx
    have hper : ∀ x, norm_from_origin ((ζ x).toapproximation_data_field_sieve_construction.Y fun o => h.choose o x) ^ 2 ≤ weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + 1 / sc.T :=
      fun x => by
        have := (hζ x).sq_norm_eq_integral_sq _ (hU x)
        linarith [(abs_le.mp this).2]
    show norm_from_origin (span_of_finset_pairwise Finset.univ fun x => (ζ x).toapproximation_data_field_sieve_construction.Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    calc ∑ x, norm_from_origin ((ζ x).toapproximation_data_field_sieve_construction.Y fun o => h.choose o x) ^ 2
        ≤ ∑ x, (weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + 1 / sc.T) := Finset.sum_le_sum fun x _ => hper x
      _ = ∑ x, weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · simpa using r_nonneg

theorem box_Y_squared_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {q₁ select_dimension : ℕ} [NeZero q₁] [NeZero select_dimension]
    (ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₁ ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) (hζ : ∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x))
    (v : Fin 3) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    norm_from_origin ((half_sum_def (some (three_point_finset v)) select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z) ^ 2 ≤
      ∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) +
        (Fintype.card (integral_section_main Φ β r) : ℝ) / sc.T := by
  rw [← y_common_value_witness _ Z one_point_weighted_sum_probabilistic_independence_bounds]
  set P := approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction with hP
  have hle : y_common_value (half_sum_def (β := β) (some (three_point_finset v)) select_dimension P) ≤ y_common_value P := by
    unfold half_sum_def
    rw [smul_linear_bilinear_form_and_sqrt_sum_estimates]
    have h1 := sieve_equidistribution.transform_does_not_increase_complexity (q' := fun _ : integral_section_main Φ β r => select_dimension) (some (three_point_finset v)) (2 * r : ℝ≥0)
      (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) P)
    rw [smul_linear_bilinear_form_and_sqrt_sum_estimates] at h1
    by_cases hρ : (total_step_count β r : ℝ≥0) = 0
    · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
      exact nonneg_bilinear_form_and_sqrt_sum_estimates_2 _
    · calc ((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) * y_common_value _ ≤ ((total_step_count β r : ℝ≥0)⁻¹ : ℝ≥0) * ((total_step_count β r : ℝ≥0) * y_common_value P) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
        _ = y_common_value P := by
            rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  have h0 := nonneg_bilinear_form_and_sqrt_sum_estimates_2 (half_sum_def (β := β) (some (three_point_finset v)) select_dimension P)
  calc y_common_value (half_sum_def (some (three_point_finset v)) select_dimension P) ^ 2 ≤ y_common_value P ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ ≤ _ := squared_bound_bilinear_form_and_sqrt_sum_estimates ζ hζ

def sqrt_sum_lower_bound_property : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q₁ select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q₁] [NeZero select_dimension],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁ →
    sc.T ^ C * select_dimension ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_real_value ≤ Real.log integral_fixed_point_structure → Real.log integral_fixed_point_structure ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log select_dimension → h_real_value ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
        ∀ (v : Fin 3) (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension),
          uniform_random_variable (fun o => (B' o, Z o)) →
            Real.sqrt (∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) - C * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ norm_from_origin ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o)))

theorem nonneg_bilinear_form_and_sqrt_sum_estimates_3 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ weighted_integral_sum_additive_combinatorics_sieve n a b := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

theorem sq_sub_sq_ineq {s e x : ℝ} (hs : 0 ≤ s) (he : 0 ≤ e) (h : s - e ≤ x) :
    s ^ 2 - 2 * s * e ≤ x ^ 2 := by
  rcases le_or_gt e s with transcendence_linear_dependence_from_unique_derivation | transcendence_linear_dependence_from_unique_derivation
  · have h0 : 0 ≤ s - e := by linarith
    have h1 : (s - e) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h 2
    nlinarith
  · nlinarith

theorem power_inequality_exponent_scale_reduction_transfer {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 729 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have pow_theta_le_t : Θ ^ (729 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (729 : ℕ)) ^ (1 / 729 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h_cast_nonneg_4]; norm_num
      _ ≤ T ^ (1 / 729 : ℝ) := Real.rpow_le_rpow (by positivity) pow_theta_le_t (by norm_num)

theorem scaled_root_bound {Θ : ℝ} {sc : sieve_parameter_context} {c : ℕ} (hc : 729 ≤ c) (hΘ : Θ ^ c ≤ sc.T) :
    Θ * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h1 := power_inequality_exponent_scale_reduction_transfer hT hc hΘ
  unfold zmod_equidistribution_main.sieve_decay_power
  have e : (sc.T ^ (-((1 / 3 : ℝ) ^ 6))) ^ 2 = sc.T ^ ((1 / 729 : ℝ) + -((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  rw [e, Real.rpow_add valuation_subring_integral]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg valuation_subring_integral.le _)

def sum_minus_linear_lower_bound_property : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q₁ select_dimension : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q₁] [NeZero select_dimension],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁ →
    sc.T ^ C * select_dimension ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_real_value ≤ Real.log integral_fixed_point_structure → Real.log integral_fixed_point_structure ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log select_dimension → h_real_value ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
        ∀ (v : Fin 3) (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension),
          uniform_random_variable (fun o => (B' o, Z o)) →
            (∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) - C * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ norm_from_origin ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o))) ^ 2

theorem sum_upper_bound_by_theta {c : ℕ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure : ℕ} [NeZero integral_fixed_point_structure]
    (hR : main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0)
    (J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) :
    (∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) ≤ Θ * (Fintype.card (integral_section_main Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := additive_combinatorics_sieve.mod_p_independence_counting.exists_pair_loc_and_nondeg integral_fixed_point_structure integral_fixed_point_structure
  have hX : uniform_random_variable X := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.fst_2 hXY
  calc (∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) ≤ ∑ _x : integral_section_main Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (spectral_character_approximation.zmod_equidistribution_main.norm_associativity_integrability.log_bound_norm_associativity_integrability (J x) hX).trans hR.env.h_log_bound_137
    _ = Θ * (Fintype.card (integral_section_main Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

theorem sqrt_implies_squared_bound (h₁ : sqrt_sum_lower_bound_property) : sum_minus_linear_lower_bound_property := by
  obtain ⟨c₁, C₁, h₁⟩ := h₁
  set K : ℝ := 4 * |C₁| with hK
  refine ⟨max c₁ 729, max C₁ K, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q₁ select_dimension _ _ _ _ hN hR bounded_section_degree hq₁ hQ hY hl₁ hl₂ hl2 hypothesis_14_2 hypothesis_19 h_witness_13
    J v B' Z hU
  have hR₁ := hR.mono (le_max_left c₁ 729)
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hQ₁ : sc.T ^ C₁ * (select_dimension : ℝ) ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le analytic_approx (le_max_left _ _))
      (Nat.cast_nonneg _)) hQ
  have hA := h₁ hN hR₁ bounded_section_degree hq₁ hQ₁ hY hl₁ hl₂ hl2 hypothesis_14_2 hypothesis_19 h_witness_13 J v B' Z hU
  have hB := sum_upper_bound_by_theta hR J
  set N : ℝ := (∑ x : integral_section_main Φ β r, weighted_integral_sum_additive_combinatorics_sieve sc.n ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η) ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) with card_def_x
  set x : ℝ := norm_from_origin ((half_sum_def (some (three_point_finset v)) Q (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y (fun o => zmod_shift_add (B' o) (Z o))) with h_x_def
  set M : ℝ := (Fintype.card (integral_section_main Φ β r) : ℝ) with hM
  have omega1_relation : 0 ≤ M := Nat.cast_nonneg _
  have h_cast_nonneg_4 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) hR.ceiling_step_bound
  have h_e_sq_le_iterate : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg (by linarith) _
  have h_approx_bound_15 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := sq_nonneg _
  have mul_le_mul_scaled : Θ * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 :=
    scaled_root_bound (le_max_right _ _) hR.env.theta_power_bound_5
  have h_pow_le_pow : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := by
    have := scaled_root_bound (Θ := 1) (sc := sc) (c := 729) le_rfl (by rw [one_pow]; exact analytic_approx)
    simpa using this
  have valuation_bound_submodule_2 : 0 ≤ N := by
    rw [card_def_x]; exact Finset.sum_nonneg fun _ _ => nonneg_bilinear_form_and_sqrt_sum_estimates_3 _ _ _
  have hs := sq_sub_sq_ineq (Real.sqrt_nonneg N) (mul_nonneg (abs_nonneg C₁) h_e_sq_le_iterate)
    (le_trans (by nlinarith [le_abs_self C₁, Real.sqrt_nonneg N]) hA)
  rw [Real.sq_sqrt valuation_bound_submodule_2] at hs
  have hsN : Real.sqrt N ≤ (1 + Θ) * M := by
    rw [Real.sqrt_le_left (by positivity)]
    rcases Nat.eq_zero_or_pos (Fintype.card (integral_section_main Φ β r)) with h0 | h0
    · have : M = 0 := by rw [hM, h0]; simp
      rw [this] at hB ⊢; nlinarith
    · have h1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast h0
      nlinarith
  have v_le_bound_expr : 2 * Real.sqrt N * (|C₁| * zmod_equidistribution_main.sieve_decay_power sc 5) ≤ K * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := by
    have h3 : 2 * Real.sqrt N * (|C₁| * zmod_equidistribution_main.sieve_decay_power sc 5) ≤ 2 * ((1 + Θ) * M) * (|C₁| * zmod_equidistribution_main.sieve_decay_power sc 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) h_e_sq_le_iterate)
    have h4 : 2 * ((1 + Θ) * M) * (|C₁| * zmod_equidistribution_main.sieve_decay_power sc 5) =
        2 * |C₁| * M * (zmod_equidistribution_main.sieve_decay_power sc 5 + Θ * zmod_equidistribution_main.sieve_decay_power sc 5) := by ring
    have h5 : 2 * |C₁| * M * (zmod_equidistribution_main.sieve_decay_power sc 5 + Θ * zmod_equidistribution_main.sieve_decay_power sc 5) ≤ 2 * |C₁| * M * (2 * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have reduction_coordinate_height_dichotomy : 2 * |C₁| * M * (2 * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2) = K * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M := by rw [hK]; ring
    linarith
  have hfin : K * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M ≤ max C₁ K * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) h_approx_bound_15) omega1_relation
  linarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.bilinear_form_and_sqrt_sum_estimates

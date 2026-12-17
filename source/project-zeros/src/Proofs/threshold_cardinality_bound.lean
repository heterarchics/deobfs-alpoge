module
public import Proofs.threshold_sieve_construction
public import Proofs.distance_entropy_bounds_2
public import Proofs.valuation_ordering_property

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

namespace cardinality_and_coefficient_bounds

theorem card_bound_injective_eval {κ m N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} (hinj : Function.Injective (lifted_eval 𝓔 N)) {pairwise_ord_bounded : ℝ}
    (hR : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) (r_nonneg : 0 ≤ pairwise_ord_bounded) :
    (Fintype.card (lifted_state 𝓔 N) : ℝ) ≤ (2 * pairwise_ord_bounded + 1) ^ (κ * (m + 1)) := by
  have hmem : ∀ x α, lifted_eval 𝓔 N x α ∈ Finset.Icc (-⌊pairwise_ord_bounded⌋) ⌊pairwise_ord_bounded⌋ := by
    intro x α
    have h := hR x α
    rw [Finset.mem_Icc]
    constructor
    · have h1 : ((-(lifted_eval 𝓔 N x α) : ℤ) : ℝ) ≤ pairwise_ord_bounded := by
        have := neg_abs_le ((lifted_eval 𝓔 N x α : ℤ) : ℝ)
        push_cast
        linarith
      have h2 : -(lifted_eval 𝓔 N x α) ≤ ⌊pairwise_ord_bounded⌋ := Int.le_floor.mpr h1
      linarith
    · exact Int.le_floor.mpr (le_trans (le_abs_self _) h)
  let f : lifted_state 𝓔 N → (is_norm_on_R2 κ m → Finset.Icc (-⌊pairwise_ord_bounded⌋) ⌊pairwise_ord_bounded⌋) := fun x α => ⟨lifted_eval 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have mem_adjoin_inverse_eval : Fintype.card (is_norm_on_R2 κ m) = κ * (m + 1) := by
    simp only [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
  rw [mem_adjoin_inverse_eval] at hc
  have hF0 : 0 ≤ ⌊pairwise_ord_bounded⌋ := Int.floor_nonneg.mpr r_nonneg
  have h0 : 0 ≤ ⌊pairwise_ord_bounded⌋ + 1 - -⌊pairwise_ord_bounded⌋ := by omega
  have e : (((⌊pairwise_ord_bounded⌋ + 1 - -⌊pairwise_ord_bounded⌋).toNat : ℕ) : ℝ) = 2 * (⌊pairwise_ord_bounded⌋ : ℝ) + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    push_cast
    ring
  have hfl := Int.floor_le pairwise_ord_bounded
  have hc' : (Fintype.card (lifted_state 𝓔 N) : ℝ) ≤ (((⌊pairwise_ord_bounded⌋ + 1 - -⌊pairwise_ord_bounded⌋).toNat : ℕ) : ℝ) ^ (κ * (m + 1)) := by
    exact_mod_cast hc
  rw [e] at hc'
  refine hc'.trans (pow_le_pow_left₀ ?_ (by linarith) _)
  have : (0 : ℝ) ≤ (⌊pairwise_ord_bounded⌋ : ℝ) := by exact_mod_cast hF0
  linarith

theorem base_case_height_scaling_covering_bounds : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem coefficient_upper_bound_four (v : option_int_type) : (mk_renaming_perm v : ℝ) ≤ 4 := by
  cases v <;> norm_num [mk_renaming_perm]

end cardinality_and_coefficient_bounds

open cardinality_and_coefficient_bounds

theorem main_threshold_theorem : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {ε Θ : ℝ} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)} {ϖ : ℝ≥0}
      {R i₀ : ℕ},
    main_hypothesis_bundle_main_sieve_estimate c sc g → zmod_equidistribution_main.sieve_condition sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (lifted_eval 𝓔 N) →
    (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    matrix_word_data.valuation_ordering_property (filter_refinement (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (zmod_equidistribution_main.sieve_decay_power sc 7) := by
  refine ⟨5, 2, fun C c denom_clearing norm_inv_two_complex_le_one => ?_⟩
  intro w sc g ε Θ κ m N _ 𝓔 ϖ R i₀ sieve_card_bound eval2_homogeneous_scaling_compatible_embedding_lifting hε hκ hm kappa_le_theta hΘ h_c_le_theta h_scaled_bound_le_threshold hϖ h_extra_param hRT hinj hB log_bound_26 h_degree_le_n
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have busemann_bundle_factor : (0 : ℝ) < Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNe : (N : ℝ) ≤ Real.exp Θ := by
    calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log valuation_bound_submodule_2).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.mpr log_bound_26
  have valuation_compat_3 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have index_membership : (C : ℝ) ^ m ≤ Θ ^ m := pow_le_pow_left₀ valuation_compat_3 h_c_le_theta m
  have h_card_le_m : (κ : ℝ) * m ≤ Θ ^ 2 := by
    rw [sq]; exact mul_le_mul kappa_le_theta hm hm0 h_cast_nonneg_4
  have h_one_le_pow_9 : ((κ : ℝ) * m) ^ C ≤ (Θ ^ 2) ^ C := pow_le_pow_left₀ (by positivity) h_card_le_m C
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.exp Θ * Θ ^ m * (Θ ^ 2) ^ C := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    have a : 1 ≤ Real.exp Θ := Real.one_le_exp h_cast_nonneg_4
    have b : 1 ≤ Θ ^ m := one_le_pow₀ h_defect_lower_bound
    have c' : 1 ≤ (Θ ^ 2) ^ C := one_le_pow₀ (one_le_pow₀ h_defect_lower_bound)
    rw [hP]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.exp Θ * Θ ^ m * (Θ ^ 2) ^ C :=
        mul_le_mul (mul_le_mul a b zero_le_one (by linarith)) c' zero_le_one (by positivity)
  have h_bound_product_4 : (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ P := by
    rw [hP]
    exact mul_le_mul (mul_le_mul hNe index_membership (by positivity) (Real.exp_pos _).le) h_one_le_pow_9 (by positivity)
      (by positivity)
  have h_card_bound_43 := card_bound_injective_eval hinj hB (by positivity)
  have h_card_sum_4 : (Fintype.card (lifted_state 𝓔 N) : ℝ) ≤ (3 * P) ^ (κ * (m + 1)) :=
    h_card_bound_43.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have log_bound_15 : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have log_nonneg_15 : 0 ≤ Real.log Θ := Real.log_nonneg h_defect_lower_bound
  have heq : Real.log (3 * P) = Real.log 3 + Θ + m * Real.log Θ + C * (2 * Real.log Θ) := by
    rw [hP, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_exp, Real.log_pow, Real.log_pow,
      Real.log_pow]
    · push_cast
      ring
    all_goals positivity
  have h_log_bound_4 : Real.log (3 * P) ≤ 4 * Θ ^ 2 := by
    rw [heq]
    have h_witness_37 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have h1 : (m : ℝ) * Real.log Θ ≤ Θ * Θ := mul_le_mul hm log_bound_15 log_nonneg_15 h_cast_nonneg_4
    have h2 : (C : ℝ) * (2 * Real.log Θ) ≤ Θ * (2 * Θ) := mul_le_mul h_c_le_theta (by linarith) (by linarith) h_cast_nonneg_4
    have h3 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_cast_nonneg_4
    linarith
  have hcard : Real.log (Fintype.card (lifted_state 𝓔 N)) ≤ Θ ^ C := by
    rcases Nat.eq_zero_or_pos (Fintype.card (lifted_state 𝓔 N)) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · have h_diag_im_lower_bound : (0 : ℝ) < Fintype.card (lifted_state 𝓔 N) := by exact_mod_cast hpos
      have h1 := Real.log_le_log h_diag_im_lower_bound h_card_sum_4
      rw [Real.log_pow] at h1
      have hk : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        have hm1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have := mul_le_mul kappa_le_theta hm1 (by positivity) h_cast_nonneg_4
        linarith
      have h_last_bound_3 : 0 ≤ Real.log (3 * P) := Real.log_nonneg (by linarith)
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) * Real.log (3 * P)       ≤ 8 * Θ ^ 4 := by
        calc ((κ * (m + 1) : ℕ) : ℝ) * Real.log (3 * P) ≤ 2      * Θ ^ 2 * (4 * Θ ^ 2) :=
              mul_le_mul hk h_log_bound_4 h_last_bound_3 (by positivity)
          _ = 8 * Θ ^ 4 := by ring
      have h5 : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ h_defect_lower_bound denom_clearing
      have z_sub_x_ne_zero : 8 * Θ ^ 4 ≤ Θ ^ 5 := by
        have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) (by       positivity)
      linarith
  have hz : ∀ i : Fin 3, matrix_word_data.valuation_ordering_property (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i) (lifted_eval 𝓔 N)))
      (Θ ^ C) (8 * m) 0 := by
    intro i
    have h := matrix_word_data.smul_preserves_property_predicate_height_bounds (mk_renaming_perm (example_values i))
      (distance_and_entropy_bounds.entropy_bound_main_distance_and_entropy_bounds (w := w) (example_values i) (lifted_eval 𝓔 N) hcard)
    refine matrix_word_data.monotone_predicate_height_bounds_3 h ?_ (by simp)
    have := mul_le_mul_of_nonneg_right (coefficient_upper_bound_four (example_values i)) (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith
  have prime_factor_result := g.beta_pos_x
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by
    rw [hϖ]
    have := Real.exp_pos (i₀ * g.η)
    positivity
  have v_positive : 0 < ϖ := by exact_mod_cast h_varpi_ne_zero
  have h_hom_bound := matrix_word_data.fiber_product_property fin3_embedding_injective base_case_height_scaling_covering_bounds (by norm_num : 0 < 3) v_positive R hz
  have hΛ : ((3 : ℝ≥0) : ℝ) * (8 * m) ≤ 100 * m := by
    push_cast
    linarith
  have hT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound norm_inv_two_complex_le_one).trans h_scaled_bound_le_threshold
  have cumulative_implication : (10000 : ℝ) ≤ sc.T := by
    have : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
    norm_num at this
    linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := by
    unfold additive_combinatorics_sieve.main_hypothesis_bundle_main_sieve_estimate additive_combinatorics_sieve.integral_section_main at sieve_card_bound
    exact sieve_card_bound.2.2.2.1
  have he : ((3 : ℝ≥0) : ℝ) * (0 + 2 / (ϖ : ℝ)) ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
    have h_sum_bound_3 : sc.T⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
      unfold zmod_equidistribution_main.sieve_decay_power
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have iterated_tower_bounds_2 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx norm_inv_two_complex_le_one
    have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.h_eta_pos_4; positivity)
    have h_open_condition : 2 / 5 * sc.T ^ 2 ≤ (ϖ : ℝ) := by
      rw [hϖ]
      have h1 : sc.T ^ 2 ≤ g.β := iterated_tower_bounds_2.trans hβ
      have h2 := mul_le_mul_of_nonneg_left he1 prime_factor_result.le
      linarith
    have hinv : sc.T⁻¹ * sc.T ^ 2 = sc.T := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h_open_condition (inv_nonneg.mpr h_t_pos_2.le)
    have h4 : 2 / (ϖ : ℝ) ≤ 1 / 3 * sc.T⁻¹ := by
      rw [div_le_iff₀ h_varpi_ne_zero]
      linarith
    push_cast
    linarith
  exact matrix_word_data.monotone_predicate_height_bounds_3 (matrix_word_data.translation_preserves_property _ (matrix_word_data.smul_preserves_property_predicate_height_bounds 3 h_hom_bound)) hΛ he

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

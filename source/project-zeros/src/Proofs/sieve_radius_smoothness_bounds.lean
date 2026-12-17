module
public import Proofs.weighted_sum_construction_3
public import Proofs.sieve_equidistribution_bound
public import Proofs.smooth_number_approx_bound
public import Proofs.valuation_ordering_property
public import Proofs.predicate_height_bounds
public import Proofs.approximation_bounds_transfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace spectral_character_approximation.normalization_structure.smoothness_bounds
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem radius_monotonicity_smoothness_bounds {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {R R' o : ℝ} (h : approximable_by_ball y R o) (hR : R ≤ R') :
    approximable_by_ball y R' o := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, step_function_threshold_probabilistic_independence_bounds.mono hu hR, hd⟩

theorem coefficient_bounded_by_two (i : Fin 3) : ∀ u : ℤ, example_values i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [example_values] at hu <;> subst hu <;> norm_num

theorem norm_at_most_four (v : option_int_type) : (mk_renaming_perm v : ℝ) ≤ 4 := by
  cases v <;> norm_num [mk_renaming_perm]

theorem evaluation_at_one_zero : good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

theorem base_vector_abs_bound {a : ℝ} (ha : 2 ≤ a) :
    (∀ v, (|(![0, 1, 2] : Fin 3 → ℤ) v| : ℝ) ≤ a) ∧ (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ a ∧
      (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ a := by
  refine ⟨fun v => ?_, ?_, ?_⟩
  · fin_cases v <;> simp <;> linarith
  · simp; linarith
  · simp; linarith

theorem ratio_bound_for_large_T {sc : sieve_parameter_context} (hT : (3600 : ℝ) ≤ sc.T) : 60 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hs0 : 0 < sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos valuation_subring_integral _
  have e : zmod_equidistribution_main.sieve_decay_power sc 5 = (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    exact Real.rpow_neg valuation_subring_integral.le _
  have hsr : sc.T ^ ((1 / 3 : ℝ) ^ 5) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_div_le_self : 60 ≤ Real.sqrt sc.T := by
    have h : Real.sqrt 3600 = 60 := by
      rw [show (3600 : ℝ) = 60 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [← h]
    exact Real.sqrt_le_sqrt hT
  have h_indep_family_2 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt valuation_subring_integral.le
  rw [e, div_le_iff₀ valuation_subring_integral, inv_mul_eq_div, le_div_iff₀ hs0]
  nlinarith [mul_le_mul_of_nonneg_right h_div_le_self (Real.sqrt_nonneg sc.T)]

theorem epsilon_sqrt_bound {sc : sieve_parameter_context} (hT : (3600 : ℝ) ≤ sc.T) :
    3 * (3 * zmod_equidistribution_main.sieve_decay_power sc 5 + 20 / sc.T) ≤ 10 * zmod_equidistribution_main.sieve_decay_power sc 5 := by
  have h := ratio_bound_for_large_T hT
  have e : 3 * (20 / sc.T) = 60 / sc.T := by ring
  linarith

theorem implies_T_ge_3600 {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) : (3600 : ℝ) ≤ sc.T :=
  calc (3600 : ℝ) ≤ 10 ^ 4 := by norm_num
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := eval2_homogeneous_scaling_compatible_embedding_lifting.1

theorem power_monotone_in_exponent_smoothness_bounds {sc : sieve_parameter_context} (hT : (1 : ℝ) ≤ sc.T) (h_ideal_gen_prop : sc.T ≤ sc.G) (n : ℕ) : sc.G ^ n ≤ sc.G ^ (n + 1) :=
  pow_le_pow_right₀ (hT.trans h_ideal_gen_prop) (Nat.le_succ n)

theorem log_product_bound_smoothness_bounds (m q : ℕ) :
    Real.log (∏ _α : Unit × Fin (m + 1), (q : ℝ)) ≤ (m + 1) * Real.log q := by
  simp [Finset.prod_const, Real.log_pow]

theorem smul_smoothness_bound {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {q q' : Φ × Fin (m + 1) → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : option_int_type) (ρ₀ : ℝ≥0) {k : ℝ} (hρ : (ρ₀ : ℝ) ≤ k)
    (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    valuation_ordering_property (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map q' v ρ₀ Y)) S (8 * (m + k)) 0 := by
  refine monotone_predicate_height_bounds_3 (smul_preserves_property_predicate_height_bounds (mk_renaming_perm v) (sieve_equidistribution.transformed_Y_spread_bound (q' := q') v ρ₀ Y hS)) ?_ (by simp)
  have h4 := norm_at_most_four v
  have h0 : (0 : ℝ) ≤ mk_renaming_perm v := NNReal.coe_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_delta_bound_3 : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg _
  calc (mk_renaming_perm v : ℝ) * (2 * ((m : ℝ) + ρ₀)) ≤ 4 * (2 * ((m : ℝ) + k)) :=
        mul_le_mul h4 (by linarith) (by positivity) (by norm_num)
    _ = 8 * (m + k) := by ring

theorem triple_smoothness_transfer {Γ : Type} [Fintype Γ] {sc : sieve_parameter_context} (hT : (1 : ℝ) ≤ sc.T) {ϖ : ℝ≥0} (h_open_condition : sc.T ≤ ϖ) (R : ℕ)
    {z : Fin 3 → approximation_data_field_sieve_construction w Γ} {S Λ : ℝ} (h : ∀ v, valuation_ordering_property (z v) S Λ 0) :
    valuation_ordering_property (approximation_data_field_sieve_construction.smul 3 (to_multilinear_map fin3_embedding_injective (1, 0) ϖ R z)) S (3 * Λ) (6 / sc.T) := by
  have hϖ : (0 : ℝ) < ϖ := by linarith
  have h_aux_2 : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  refine monotone_predicate_height_bounds_3 (smul_preserves_property_predicate_height_bounds 3 (fiber_product_property fin3_embedding_injective evaluation_at_one_zero (by norm_num) h_aux_2 R h)) (by norm_num) ?_
  have : (2 : ℝ) / ϖ ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) h_open_condition
  have e : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have nonzero_weight_existence_main_implication_chains_2 : 6 / sc.T = 3 * (2 / sc.T) := by ring
  rw [e, nonzero_weight_existence_main_implication_chains_2]
  linarith

end spectral_character_approximation.normalization_structure.smoothness_bounds

namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem main_smoothness_and_radius_result {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {m k : ℕ} (main_conjunction_third_group_holds : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (hst : decreasing_truncated_sequence_prop sc.n a) (ha : ∀ j μ, a j μ ≤ 1) {q q' : ℕ} [NeZero q] [NeZero q']
    (J : w.field_sieve_data sc q a) (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (nonvanishing_log_representation : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (h_open_condition : sc.T ≤ ϖ) (h_varpi_le_sc : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (h_smul_collinear : (R : ℝ) ≤ sc.G ^ 4) :
    matrix_word_data.shift_invariance_bounds (construct_from_J m k J q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * zmod_equidistribution_main.sieve_decay_power sc 5) ∧
    matrix_word_data.valuation_ordering_property (construct_from_J m k J q' ϖ R) ((m + 1) * Real.log q) (24 * (m + k)) (6 / sc.T) ∧
    ∀ v : option_int_type, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (m + 1) => q') v (optional_nnreal_val k v)
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (m + 1) => q) (optional_nnreal_val k v) fun _ => J))) (R / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  have hT : (3600 : ℝ) ≤ sc.T := smoothness_bounds.implies_T_ge_3600 eval2_homogeneous_scaling_compatible_embedding_lifting
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_log_bound_81 : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have h_log_inverse_eq : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have all_evals_vanish_3 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ h_varpi_ne_zero]
    linarith
  have almost_every : ∀ v : option_int_type, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (m + 1) => q') v (optional_nnreal_val k v)
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (m + 1) => q) (optional_nnreal_val k v) fun _ => J))) (sc.G ^ 4) (sc.G ^ 20)
        (1 / sc.T) ∧
      approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (m + 1) => q') v (optional_nnreal_val k v)
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (m + 1) => q) (optional_nnreal_val k v) fun _ => J))) (R / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
    intro v boolean_component_weight
    have hρ : (optional_nnreal_val k v : ℝ) ≤ k := by cases v <;> simp [optional_nnreal_val]
    have hc : (mk_renaming_perm v : ℝ) + m + optional_nnreal_val k v ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [smoothness_bounds.norm_at_most_four v]
    exact ⟨sieve_equidistribution.approximation_bounds.smooth_number_approximation_bound eval2_homogeneous_scaling_compatible_embedding_lifting v boolean_component_weight (mk_renaming_perm v) (optional_nnreal_val k v) hc (fun _ => J) (fun _ _ => hQ)
        (fun _ => hq') (fun _ => h_log_inverse_eq) hcard,
      smoothness_bounds.radius_monotonicity_smoothness_bounds (sieve_equidistribution.secondary_sieve_bound eval2_homogeneous_scaling_compatible_embedding_lifting v boolean_component_weight (optional_nnreal_val k v) (mk_renaming_perm v) hc (fun _ => J) (fun _ => hq')
        (fun _ => nonvanishing_log_representation) hcard) all_evals_vanish_3⟩
  refine ⟨?_, ?_, fun v boolean_component_weight => (almost_every v boolean_component_weight).2⟩
  · unfold construct_from_J scaled_combination_filter
    refine predicate_monotone_upper_predicate_height_bounds (step_function_approximation_bounds.smul_bound_step_function_approximation_bounds (o := zmod_equidistribution_main.sieve_decay_power sc 5) eval2_homogeneous_scaling_compatible_embedding_lifting fin3_embedding_injective le_rfl (by push_cast; linarith)
      smoothness_bounds.evaluation_at_one_zero (smoothness_bounds.base_vector_abs_bound (by linarith)) ϖ h_open_condition h_varpi_le_sc R h_smul_collinear _
      (fun i => (almost_every _ (smoothness_bounds.coefficient_bounded_by_two i)).2) (fun i => (almost_every _ (smoothness_bounds.coefficient_bounded_by_two i)).1))
      (smoothness_bounds.power_monotone_in_exponent_smoothness_bounds analytic_approx sc.t_upper_bound 4) (smoothness_bounds.power_monotone_in_exponent_smoothness_bounds analytic_approx sc.t_upper_bound 30) (smoothness_bounds.epsilon_sqrt_bound hT)
  · unfold construct_from_J scaled_combination_filter
    refine monotone_predicate_height_bounds_3 (smoothness_bounds.triple_smoothness_transfer analytic_approx h_open_condition R fun i => smoothness_bounds.smul_smoothness_bound (example_values i) (optional_nnreal_val k (example_values i))
      (k := k) (by cases example_values i <;> simp [optional_nnreal_val]) _ (smoothness_bounds.log_product_bound_smoothness_bounds m q)) (by linarith) le_rfl

theorem sieving_bound_with_log_constraints {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) {g : Parameters} {f : ℕ → ℕ} (bilinear_form_neg_left : ∀ i, f i ≤ sc.n) {r k m : ℕ}
    (hr : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) {Q q' : ℕ} [NeZero Q] [NeZero q']
    (J₁ : ∀ α, w.field_sieve_data sc Q (truncated_weighted_sum_by_index g f r k α)) (multiplicative_map_structure : ∀ α, w.field_sieve_data sc Q (truncated_weighted_sum_above_index g f r m α))
    (hQ : 3 ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (nonvanishing_log_representation : Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (h_open_condition : sc.T ≤ ϖ) (h_varpi_le_sc : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (h_smul_collinear : (R : ℝ) ≤ sc.G ^ 4) :
    matrix_word_data.shift_invariance_bounds (construct_from_J1_J2 r k m J₁ multiplicative_map_structure q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * zmod_equidistribution_main.sieve_decay_power sc 5) ∧
    matrix_word_data.valuation_ordering_property (construct_from_J1_J2 r k m J₁ multiplicative_map_structure q' ϖ R) ((r + 1) * Real.log Q) (24 * r) (6 / sc.T) := by
  have hT : (3600 : ℝ) ≤ sc.T := smoothness_bounds.implies_T_ge_3600 eval2_homogeneous_scaling_compatible_embedding_lifting
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_varpi_ne_zero : (0 : ℝ) < ϖ := by linarith
  have h_log_bound_81 : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have h_log_eq : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have all_evals_vanish_3 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ h_varpi_ne_zero]
    linarith
  have hc : ∀ v : option_int_type, (mk_renaming_perm v : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun v => by
    have := smoothness_bounds.norm_at_most_four v
    push_cast
    linarith
  have shift_invariance_4 : matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul (mk_renaming_perm none) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q') none 0
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 multiplicative_map_structure))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm none) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q') none 0
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 multiplicative_map_structure))) (R / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
    have boolean_component_weight : ∀ u : ℤ, (none : option_int_type) = some u → |u| ≤ 2 := fun u h => by cases h
    exact ⟨sieve_equidistribution.approximation_bounds.smooth_number_approximation_bound eval2_homogeneous_scaling_compatible_embedding_lifting none boolean_component_weight (mk_renaming_perm none) 0 (hc none) multiplicative_map_structure (fun _ _ => hQ)
        (fun _ => hq') (fun _ => h_log_eq) hcard,
      smoothness_bounds.radius_monotonicity_smoothness_bounds (sieve_equidistribution.secondary_sieve_bound eval2_homogeneous_scaling_compatible_embedding_lifting none boolean_component_weight 0 (mk_renaming_perm none) (hc none) multiplicative_map_structure (fun _ => hq')
        (fun _ => nonvanishing_log_representation) hcard) all_evals_vanish_3⟩
  have shift_invariance_bound : ∀ u : ℤ, |u| ≤ 2 → matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul (mk_renaming_perm (some u)) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q')
        (some u) 0 (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 J₁))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm (some u)) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q') (some u) 0
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 J₁))) (R / ϖ) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
    intro u hu
    have boolean_component_weight : ∀ u' : ℤ, (some u : option_int_type) = some u' → |u'| ≤ 2 := fun u' h => by
      cases h
      exact hu
    exact ⟨sieve_equidistribution.approximation_bounds.smooth_number_approximation_bound eval2_homogeneous_scaling_compatible_embedding_lifting (some u) boolean_component_weight (mk_renaming_perm (some u)) 0 (hc (some u)) J₁ (fun _ _ => hQ)
        (fun _ => hq') (fun _ => h_log_eq) hcard,
      smoothness_bounds.radius_monotonicity_smoothness_bounds (sieve_equidistribution.secondary_sieve_bound eval2_homogeneous_scaling_compatible_embedding_lifting (some u) boolean_component_weight 0 (mk_renaming_perm (some u)) (hc (some u)) J₁
        (fun _ => hq') (fun _ => nonvanishing_log_representation) hcard) all_evals_vanish_3⟩
  have h2 : |(-2 : ℤ)| ≤ 2 := by norm_num
  have h1 : |(-1 : ℤ)| ≤ 2 := by norm_num
  have h_cell_lifting : valuation_ordering_property (approximation_data_field_sieve_construction.smul (mk_renaming_perm none) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q') none 0
      (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 multiplicative_map_structure))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 :=
    smoothness_bounds.smul_smoothness_bound none 0 (by simp) _ (smoothness_bounds.log_product_bound_smoothness_bounds r Q)
  have h_cell_lift : ∀ u : ℤ, valuation_ordering_property (approximation_data_field_sieve_construction.smul (mk_renaming_perm (some u)) (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (r + 1) => q') (some u) 0
      (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) 0 J₁))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 := fun u =>
    smoothness_bounds.smul_smoothness_bound (some u) 0 (by simp) _ (smoothness_bounds.log_product_bound_smoothness_bounds r Q)
  refine ⟨?_, ?_⟩
  · unfold construct_from_J1_J2 scaled_combination_filter
    refine predicate_monotone_upper_predicate_height_bounds (step_function_approximation_bounds.smul_bound_step_function_approximation_bounds (o := zmod_equidistribution_main.sieve_decay_power sc 5) eval2_homogeneous_scaling_compatible_embedding_lifting fin3_embedding_injective le_rfl (by push_cast; linarith)
      smoothness_bounds.evaluation_at_one_zero (smoothness_bounds.base_vector_abs_bound (by linarith)) ϖ h_open_condition h_varpi_le_sc R h_smul_collinear _ ?_ ?_)
      (smoothness_bounds.power_monotone_in_exponent_smoothness_bounds analytic_approx sc.t_upper_bound 4) (smoothness_bounds.power_monotone_in_exponent_smoothness_bounds analytic_approx sc.t_upper_bound 30) (smoothness_bounds.epsilon_sqrt_bound hT)
    · intro i
      fin_cases i
      exacts [shift_invariance_4.2, (shift_invariance_bound _ h2).2, (shift_invariance_bound _ h1).2]
    · intro i
      fin_cases i
      exacts [shift_invariance_4.1, (shift_invariance_bound _ h2).1, (shift_invariance_bound _ h1).1]
  · unfold construct_from_J1_J2 scaled_combination_filter
    refine monotone_predicate_height_bounds_3 (smoothness_bounds.triple_smoothness_transfer (Λ := 8 * ((r : ℝ) + 0)) analytic_approx h_open_condition R ?_) (by linarith) le_rfl
    intro i
    fin_cases i
    exacts [h_cell_lifting, h_cell_lift _, h_cell_lift _]

end spectral_character_approximation.normalization_structure

module
public import Proofs.residue_sieve_approximation
public import Proofs.bijective_action_lattice_bound
public import Proofs.scaling_approximation_error
public import Proofs.shift_weight_algebra
public import Proofs.approximate_covering_bounds
public import Proofs.bounded_coefficients

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.fiber_triple_weighted_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.bounded_coefficient_properties

private def vertex_weight_option_int : option_int_type → ℕ
  | none => 4
  | some _ => 3

private theorem vertex_weight_cast_to_nonneg_real (v : option_int_type) : mk_renaming_perm v = (vertex_weight_option_int v : ℝ≥0) := by
  cases v <;> simp [mk_renaming_perm, vertex_weight_option_int]

private theorem coefficient_upper_bound_four (v : option_int_type) : ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by
  cases v <;> norm_num [mk_renaming_perm]

private theorem vertex_weight_nat_le_four (v : option_int_type) : vertex_weight_option_int v ≤ 4 := by
  cases v <;> simp [vertex_weight_option_int]

private theorem triple_weighted_sum_equals_finite_sum (ρ : option_int_type → ℕ) :
    triple_weighted_sum_sieve_approximation_main_theorems (fun v => (ρ v : ℝ≥0)) = ((∑ i : Fin 3, vertex_weight_option_int (example_values i) * ρ (example_values i) : ℕ) : ℝ≥0) := by
  simp only [triple_weighted_sum_sieve_approximation_main_theorems, vertex_weight_cast_to_nonneg_real]
  push_cast
  rfl

private theorem smul_distrib_over_pi {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] (c : ℝ≥0) (F : ∀ α, approximation_data_field_sieve_construction w (Γ α)) :
    approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x F) = approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul c (F α) := by
  apply spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra.bundle_section_ext
  funext X
  show c • span_of_finset_pairwise Finset.univ (fun α => (F α).Y fun o => X o α) =
    span_of_finset_pairwise Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold span_of_finset_pairwise
  generalize (Finset.univ : Finset σ).toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, normed_smul_metric_space.smul_dist_add, ih]

private theorem epsilon_pos_and_inverse_bound {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} (hR : main_hypothesis_bundle_main_sieve_estimate c sc g) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) : 0 < (ϖ : ℝ) ∧ (ϖ : ℝ)⁻¹ ≤ 3 * (sc.T ^ 8)⁻¹ := by
  have term_dkpmwk : g.β⁻¹ ≤ sc.τ := hR.1.2
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  have exp_nilpotent_intertiner : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have he0 := sc.chain_edge_lengths_positive
  have h_varpi_ne_zero : 0 < (ϖ : ℝ) := by rw [hϖ]; positivity
  refine ⟨h_varpi_ne_zero, ?_⟩
  have hτ : sc.τ ≤ (sc.T ^ 8)⁻¹ := by
    have h1 := sc.tau_le_bound_2
    have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.linear_log_cubic_bound valuation_subring_integral.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    have h4 : (1 / sc.T / sc.T) ^ 4 = (sc.T ^ 8)⁻¹ := by field_simp
    linarith
  have h_witt_vector : g.β⁻¹ ≤ (sc.T ^ 8)⁻¹ := term_dkpmwk.trans hτ
  have le_bound_x : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]; nlinarith
  have h5 : (ϖ : ℝ)⁻¹ ≤ (2 / 5 * g.β)⁻¹ := inv_anti₀ (by positivity) le_bound_x
  have reduction_coordinate_height_dichotomy : (2 / 5 * g.β)⁻¹ = 5 / 2 * g.β⁻¹ := by field_simp
  have h7 : (0 : ℝ) ≤ (sc.T ^ 8)⁻¹ := by positivity
  linarith

private theorem moment_six_bounds (sc : sieve_parameter_context) :
    0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ∧ zmod_equidistribution_main.sieve_decay_power sc 6 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 ∧ sc.T⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  refine ⟨by unfold zmod_equidistribution_main.sieve_decay_power; positivity, ?_, ?_⟩
  · unfold zmod_equidistribution_main.sieve_decay_power
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num
  · unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num

private theorem sieve_error_term_bounds {T Θ M Gc S ϖ δ' o o₁ nonzero_weight_existence_main_implication_chains_2 h_weight : ℝ} (hT : 100 ≤ T) (h_cast_nonneg_4 : 0 ≤ Θ) (h_scaled_bound_le_threshold : Θ ≤ T)
    (hM : 1 ≤ M) (h_comap_aeval : Gc ≤ M) (h_min_spec : 0 ≤ Gc) (subordinate_pair : Gc ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ 12 * Θ)
    (hϖ : 0 < ϖ) (inverse_bound : ϖ⁻¹ ≤ 3 * (T ^ 8)⁻¹) (h_delta_prime_bound : 0 ≤ δ') (ho : 0 ≤ o) (ho₁ : o₁ = 8 * Θ * (T ^ 10)⁻¹)
    (h_approx_bound_15 : 0 ≤ nonzero_weight_existence_main_implication_chains_2) (h_iterate_growth : nonzero_weight_existence_main_implication_chains_2 ≤ h_weight) (aw_sq_bound : T⁻¹ ≤ h_weight) :
    3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 / ϖ) +
        2 * (3 * ((2 * o₁ + 22 / ϖ) * Gc) + √(Gc * (3 * (10 * (1 + S) * o₁ + 100 * (1 + S) / ϖ) + nonzero_weight_existence_main_implication_chains_2) ^ 2)) ≤
      100 * (δ' + o + h_weight) * √M := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_moller_condition : T * T⁻¹ = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  set v := T⁻¹ with boolean_component_weight
  have cons_le_sum_pairs : 0 < v := inv_pos.mpr valuation_subring_integral
  have hv1 : v ≤ 1 / 100 := by
    rw [boolean_component_weight, inv_le_comm₀ valuation_subring_integral (by norm_num)]
    norm_num
    linarith
  rw [← inv_pow] at inverse_bound ho₁
  rw [← boolean_component_weight] at inverse_bound ho₁
  set q := ϖ⁻¹ with hq
  have zero_character_bounded_denominator : 0 < q := inv_pos.mpr hϖ
  simp only [div_eq_mul_inv]
  rw [← hq]
  have tail_sum_nonneg_3 : 0 ≤ o₁ := by
    rw [ho₁]
    exact mul_nonneg (mul_nonneg (by norm_num) h_cast_nonneg_4) (pow_nonneg cons_le_sum_pairs.le _)
  have h_o_one_bound : o₁ ≤ 8 * v ^ 9 := by
    rw [ho₁]
    have h1 : Θ * v ^ 10 ≤ T * v ^ 10 := mul_le_mul_of_nonneg_right h_scaled_bound_le_threshold (pow_nonneg cons_le_sum_pairs.le _)
    have h2 : T * v ^ 10 = v ^ 9 := by linear_combination v ^ 9 * h_moller_condition
    have h3 : 8 * Θ * v ^ 10 = 8 * (Θ * v ^ 10) := by ring
    rw [h3]
    linarith
  have h_order_monotone : Gc * o₁ ≤ 8 * v ^ 8 := by
    have h1 : Gc * o₁ ≤ T * (8 * v ^ 9) := mul_le_mul subordinate_pair h_o_one_bound tail_sum_nonneg_3 (by linarith)
    have h2 : T * (8 * v ^ 9) = 8 * v ^ 8 := by linear_combination 8 * v ^ 8 * h_moller_condition
    linarith
  have h_g_bound : Gc * q ≤ 3 * v ^ 7 := by
    have h1 : Gc * q ≤ T * (3 * v ^ 8) := mul_le_mul subordinate_pair inverse_bound zero_character_bounded_denominator.le (by linarith)
    have h2 : T * (3 * v ^ 8) = 3 * v ^ 7 := by linear_combination 3 * v ^ 7 * h_moller_condition
    linarith
  have h_s_le_w : 1 + S ≤ 13 * T := by linarith
  have h_s_ge_ten : 0 ≤ 1 + S := by linarith
  have hSo : (1 + S) * o₁ ≤ 104 * v ^ 8 := by
    have h1 : (1 + S) * o₁ ≤ (13 * T) * (8 * v ^ 9) := mul_le_mul h_s_le_w h_o_one_bound tail_sum_nonneg_3 (by linarith)
    have h2 : (13 * T) * (8 * v ^ 9) = 104 * v ^ 8 := by linear_combination 104 * v ^ 8 * h_moller_condition
    linarith
  have h_bilinear_bound_2 : (1 + S) * q ≤ 39 * v ^ 7 := by
    have h1 : (1 + S) * q ≤ (13 * T) * (3 * v ^ 8) := mul_le_mul h_s_le_w inverse_bound zero_character_bounded_denominator.le (by linarith)
    have h2 : (13 * T) * (3 * v ^ 8) = 39 * v ^ 7 := by linear_combination 39 * v ^ 7 * h_moller_condition
    linarith
  have h_pow_le_13 : v ^ 8 ≤ v ^ 7 := pow_le_pow_of_le_one cons_le_sum_pairs.le (by linarith) (by norm_num)
  have v_pow_nonneg_2 : 0 ≤ v ^ 7 := pow_nonneg cons_le_sum_pairs.le _
  set X := 3 * (10 * (1 + S) * o₁ + 100 * (1 + S) * q) + nonzero_weight_existence_main_implication_chains_2 with hX
  have hXe : X = 30 * ((1 + S) * o₁) + 300 * ((1 + S) * q) + nonzero_weight_existence_main_implication_chains_2 := by rw [hX]; ring
  have h_log_height_nonneg_4 : 0 ≤ X := by
    rw [hXe]
    have := mul_nonneg h_s_ge_ten tail_sum_nonneg_3
    have := mul_nonneg h_s_ge_ten zero_character_bounded_denominator.le
    linarith
  have h_witness_59 : X ≤ 15000 * v ^ 7 + h_weight := by
    rw [hXe]
    linarith
  have hsG : √(Gc * X ^ 2) = √Gc * X := by
    rw [Real.sqrt_mul h_min_spec, Real.sqrt_sq h_log_height_nonneg_4]
  rw [hsG]
  have b_mem_m : 1 ≤ √M := Real.one_le_sqrt.mpr hM
  have h_sqrt_bound_18 : √Gc ≤ √M := Real.sqrt_le_sqrt h_comap_aeval
  have ceiling_quotient_formula : √Gc * X ≤ √M * (15000 * v ^ 7 + h_weight) :=
    mul_le_mul h_sqrt_bound_18 h_witness_59 h_log_height_nonneg_4 (by linarith)
  have k1' : √Gc * X ≤ 15000 * (v ^ 7 * √M) + h_weight * √M := by
    have : √M * (15000 * v ^ 7 + h_weight) = 15000 * (v ^ 7 * √M) + h_weight * √M := by ring
    linarith
  have le_self_pow_six : v ^ 6 ≤ (1 / 100) ^ 6 := pow_le_pow_left₀ cons_le_sum_pairs.le hv1 6
  have h_discriminant_eq : 32000 * v ^ 7 ≤ v := by
    have e1 : 32000 * v ^ 7 = v * (32000 * v ^ 6) := by ring
    have e2 : 32000 * v ^ 6 ≤ 1 := by norm_num at le_self_pow_six ⊢; linarith
    rw [e1]
    calc v * (32000 * v ^ 6) ≤ v * 1 := mul_le_mul_of_nonneg_left e2 cons_le_sum_pairs.le
      _ = v := mul_one v
  have h_sqrt_nonneg_10 : 0 ≤ √M := by linarith
  have degree_formula_local_embedding_approximation : o ≤ o * √M := le_mul_of_one_le_right ho b_mem_m
  have unit_shift_lemma : v ^ 7 ≤ v ^ 7 * √M := le_mul_of_one_le_right v_pow_nonneg_2 b_mem_m
  have pair_four_eq_neg_2 : 32000 * (v ^ 7 * √M) ≤ h_weight * √M := by
    have : 32000 * (v ^ 7 * √M) = (32000 * v ^ 7) * √M := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (h_discriminant_eq.trans aw_sq_bound) h_sqrt_nonneg_10
  have pair_five_eq_inv : 0 ≤ δ' * √M := mul_nonneg h_delta_prime_bound h_sqrt_nonneg_10
  have bounded_isotropic_set_cardinality : 0 ≤ h_weight * √M := mul_nonneg (le_trans cons_le_sum_pairs.le aw_sq_bound) h_sqrt_nonneg_10
  have ackermann_7_realization : 0 ≤ o * √M := mul_nonneg ho h_sqrt_nonneg_10
  have eL : 3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 * q) +
      2 * (3 * ((2 * o₁ + 22 * q) * Gc) + √Gc * X) =
      12 * (δ' * √M) + 60 * o + 72 * (Gc * o₁) + 300 * q + 132 * (Gc * q) + 2 * (√Gc * X) := by ring
  have inverse_complexity_factor : 100 * (δ' + o + h_weight) * √M = 100 * (δ' * √M) + 100 * (o * √M) + 100 * (h_weight * √M) := by ring
  rw [eL, inverse_complexity_factor]
  linarith

theorem main_approximation_theorem_fiber_triple_weighted_bounds : ∀ c₀ ce : ℕ, ∃ C₁ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 1 ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T →
    (sc.T ^ ce)⁻¹ ≤ sc.e →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → zmod_equidistribution_main.sieve_condition sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ), kl ≤ i₀ → i₀ + uniform_zero_bound ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), 𝓔.Nonempty → Function.Injective (lifted_eval 𝓔 N) →
      (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      matrix_word_data.corner_distance_structure (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R) (matrix_word_data.perturbed_element_construction (5 * m : ℝ≥0) id (filter_refinement 𝓔 N ϖ R)) (zmod_equidistribution_main.sieve_decay_power sc 6) →
      matrix_word_data.valuation_ordering_property (filter_refinement (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (zmod_equidistribution_main.sieve_decay_power sc 7) →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : index_type_sieve_approximation_main_theorems G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : option_int_type → approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (ρ : option_int_type → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, matrix_word_data.valuation_ordering_property (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (lift_residue_map 𝓔 N) (x v)
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction (ρ v : ℝ≥0) id (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) (δ' * √(Fintype.card (index_type_sieve_approximation_main_theorems G κ m)))) →
      Le (lift_residue_map 𝓔 N) (scaled_combination_filter ϖ Rx x)
        (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction ((5 * m : ℝ≥0) + triple_weighted_sum_sieve_approximation_main_theorems fun v => (ρ v : ℝ≥0)) id (filter_refinement (w := w) 𝓔 N ϖ R))
        (C₁ * (δ' + o + zmod_equidistribution_main.sieve_decay_power sc 7) * √(Fintype.card (index_type_sieve_approximation_main_theorems G κ m))) := by
  intro c₀ ce
  refine ⟨100, ?_⟩
  intro C c h_mv_poly_subst_adjoin hc w sc g parameter_constraints_main h_extra_27 hce h_beta_in_g h_pow_le_17 h_omega_tends_zero ε Θ m κ hε epsilon_minus_one_mem hη hκ hm hmn h_m_le_theta kappa_le_theta h_param_16 hY hΘ h_c_le_theta
    h_scaled_bound_le_threshold ϖ i₀ kl uniform_zero_bound exists_compatible_beta h_coeff_integrality hϖ val_lt_log kl_lower_bound N _ hN log_bound_26 𝓔 h_empty hinj log_height_upper_bound_height_bounds_and_monotonicity R hR1 valuation_compat box_extension_bound infimum_related_value G _ _ _ q _ x ρ
    δ' S Λ e hG hS hΛ hρ hq hx Rx o hxR hle
  set M : ℕ := Fintype.card (index_type_sieve_approximation_main_theorems G κ m) with matrix_def_proof
  obtain ⟨h_varpi_ne_zero, inverse_not_in_open⟩ := epsilon_pos_and_inverse_bound parameter_constraints_main hϖ
  have ht : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_varpi_ne_zero
  have existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by decide, fun v => by simp⟩
  have hk : 0 < 3 := by norm_num
  have h_r_le_8d : (ϖ : ℝ) * Θ ^ 8 ≤ R :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h_mv_poly_subst_adjoin) h_varpi_ne_zero.le).trans hR1
  obtain ⟨h_finite_int_field, i_eq_map, hIP⟩ := bounded_coeff_triple_conclusion (w := w) (sc := sc) hc (by omega) hε epsilon_minus_one_mem hκ hm h_m_le_theta kappa_le_theta hΘ h_c_le_theta h_scaled_bound_le_threshold hN log_bound_26
    hinj log_height_upper_bound_height_bounds_and_monotonicity h_varpi_ne_zero h_r_le_8d
  set o₁ : ℝ := 8 * Θ * (sc.T ^ 10)⁻¹ with ho₁
  set z : Fin 3 → approximation_data_field_sieve_construction w (lifted_state 𝓔 N) := fun i =>
    matrix_word_data.perturbed_element_construction ((vertex_weight_option_int (example_values i) * ρ (example_values i) : ℕ) : ℝ≥0) id
      (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i) (lifted_eval 𝓔 N))) with hz
  have h_smul_gauge : ∀ i : Fin 3, approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i))
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction (ρ (example_values i) : ℝ≥0) id (make_filter_object (w := w) m (example_values i) (lifted_eval 𝓔 N))) =
      approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => z i := by
    intro i
    have hc' : mk_renaming_perm (example_values i) * (ρ (example_values i) : ℝ≥0) = ((vertex_weight_option_int (example_values i) * ρ (example_values i) : ℕ) : ℝ≥0) := by
      rw [vertex_weight_cast_to_nonneg_real]; push_cast; ring
    rw [smul_distrib_over_pi]
    congr 1
    funext _
    rw [spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra.shift_smul_commute, hc']
  have pow_four_inv_four : ∀ i : Fin 3, ((vertex_weight_option_int (example_values i) * ρ (example_values i) : ℕ) : ℝ) ≤ 4 * Θ := by
    intro i
    push_cast
    exact mul_le_mul (by exact_mod_cast vertex_weight_nat_le_four _) (hρ _) (by positivity) (by norm_num)
  have hzI : ∀ i, matrix_word_data.approximable_by_ball (z i) (R / ϖ) o₁ := fun i => i_eq_map _ _ (pow_four_inv_four i)
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have tail_sum_nonneg_3 : 0 ≤ o₁ := mul_nonneg (mul_nonneg (by norm_num) h_cast_nonneg_4) (inv_nonneg.mpr (pow_nonneg valuation_subring_integral.le _))
  have kappa_pos : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have m_pos_2 : 0 < M := Fintype.card_pos_iff.mpr ⟨((Classical.arbitrary G, ⟨0, kappa_pos⟩), 0)⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast m_pos_2
  have b_mem_m : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have : Nonempty 𝓔 := h_empty.to_subtype
  obtain ⟨E, -, -, hE, -⟩ := exists_power_r_divisors ((∀ α, ZMod (q α)) × (G → lifted_state 𝓔 N)) ∅
  have delta_nonneg : 0 ≤ δ' := by
    have h := dist_nonneg.trans ((hle none).2 (fun ω => (E ω).1) (fun ω => (E ω).2) hE)
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) b_mem_m
    linarith
  have h_o_nonneg : 0 ≤ o := by
    have h_k_exists_2 : uniform_random_variable (shifted_pair (fun ω => (E ω).1) (fun ω => (E ω).2)) := hE
    obtain ⟨u, -, hd⟩ := hxR none (fun ω => (E ω).1) (indep_pair_iff_probabilistic_independence_bounds_3.mp h_k_exists_2).1
    exact dist_nonneg.trans hd
  have hyI : ∀ i : Fin 3, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => z i) (((Fintype.card G * R : ℕ) : ℝ) / ϖ)
      (Fintype.card G * o₁) := by
    intro i
    refine bounded_coeff_monotone_increasing (bounded_coeff_pi_mul fun _ => hzI i) (le_of_eq ?_) le_rfl
    push_cast
    ring
  have hA : ∀ i : Fin 3, Le (lift_residue_map 𝓔 N) (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (x (example_values i)))
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => z i) (4 * (δ' * √(M : ℝ))) := by
    intro i
    rw [← h_smul_gauge i]
    exact matrix_word_data.le_monotone_in_delta (matrix_word_data.smul_le_mono (hle _) _)
      (mul_le_mul_of_nonneg_right (coefficient_upper_bound_four _) (mul_nonneg delta_nonneg b_mem_m.le))
  have h_min_spec : (0 : ℝ) ≤ Fintype.card G * o₁ := mul_nonneg (Nat.cast_nonneg _) tail_sum_nonneg_3
  have h_b_applied := matrix_word_data.lattice_distance_bound_predicate_height_bounds fin3_embedding_injective existence_special_eigenvector hk ht (R := Rx) (R' := Fintype.card G * R)
    (ξ := fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (x (example_values i))) (y := fun i => approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => z i)
    (o := o + Fintype.card G * o₁) hA
    (fun i => bounded_coeff_monotone_increasing (hxR _) le_rfl (by linarith)) (fun i => bounded_coeff_monotone_increasing (hyI i) le_rfl (by linarith))
  have hD := matrix_word_data.smul_le_mono h_b_applied 3
  have modular_form_fourier_parity := matrix_word_data.approximation_bound_composite fin3_embedding_injective existence_special_eigenvector hk ht (σ := G) (R := Fintype.card G * R) (R' := R) le_rfl
    (fun i (_ : G) => z i) (o := o₁) (fun i _ => hzI i)
  have linear_comb_eq := matrix_word_data.corner_distance_structure.smul 3 modular_form_fourier_parity
  rw [smul_distrib_over_pi] at linear_comb_eq
  have bad_set := spectral_character_approximation.sieve_equidistribution.composite_approximation_error_bound_sieve_equidistribution fin3_embedding_injective existence_special_eigenvector hk ht (R := R) (R₀ := R)
    (fun i => vertex_weight_option_int (example_values i) * ρ (example_values i))
    (fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (make_filter_object (w := w) m (example_values i) (lifted_eval 𝓔 N)))
    (o := o₁) (fun i => h_finite_int_field _) (fun i => i_eq_map _ _ (pow_four_inv_four i)) hIP
  have lie_algebra_map_structure := matrix_word_data.corner_distance_structure.smul 3 bad_set
  rw [spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra.shift_smul_commute] at lie_algebra_map_structure
  have h3 : (3 : ℝ≥0) * (((∑ v : Fin 3, vertex_weight_option_int (example_values v) * ρ (example_values v) : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) =
      triple_weighted_sum_sieve_approximation_main_theorems fun v => (ρ v : ℝ≥0) := by
    rw [triple_weighted_sum_equals_finite_sum]
    push_cast
    field_simp
  rw [h3] at lie_algebra_map_structure
  have mu_transform := matrix_word_data.corner_distance_structure.perturbed_element_construction (triple_weighted_sum_sieve_approximation_main_theorems fun v => (ρ v : ℝ≥0)) id box_extension_bound
  rw [spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra.shift_composition_additive_shift_weight_algebra] at mu_transform
  have E2 := spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra.distance_triangle lie_algebra_map_structure mu_transform
  have lie_adjugation_intertwining := matrix_word_data.corner_distance_structure.iInf_mem_x (σ := G) (fun _ : G => E2)
  have E := spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra.distance_triangle linear_comb_eq lie_adjugation_intertwining
  have hF := matrix_word_data.le_approximate_triangle_y hD E
  refine matrix_word_data.le_monotone_in_delta hF ?_
  obtain ⟨h_approx_bound_15, h_iterate_growth, aw_sq_bound⟩ := moment_six_bounds sc
  have theta_le_sc : Θ ≤ sc.T := (le_self_pow₀ (by linarith) (by omega)).trans h_scaled_bound_le_threshold
  have h_comap_aeval : (Fintype.card G : ℝ) ≤ M := by
    have : Fintype.card G ≤ M := by
      rw [matrix_def_proof, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos kappa_pos (Nat.succ_pos m))
    exact_mod_cast this
  have hS0 : (0 : ℝ) ≤ ∑ v : Fin 3, ((vertex_weight_option_int (example_values v) * ρ (example_values v) : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hS : ∑ v : Fin 3, ((vertex_weight_option_int (example_values v) * ρ (example_values v) : ℕ) : ℝ) ≤ 12 * Θ := by
    rw [Fin.sum_univ_three]
    linarith [pow_four_inv_four 0, pow_four_inv_four 1, pow_four_inv_four 2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_ofNat, Nat.cast_ofNat]
  exact sieve_error_term_bounds sc.sc_T_lower_bound h_cast_nonneg_4 theta_le_sc hM1 h_comap_aeval (Nat.cast_nonneg _) hG hS0 hS h_varpi_ne_zero inverse_not_in_open delta_nonneg h_o_nonneg rfl h_approx_bound_15 h_iterate_growth aw_sq_bound

end fiber_triple_weighted_bounds

end spectral_character_approximation.pairing_pattern_structure

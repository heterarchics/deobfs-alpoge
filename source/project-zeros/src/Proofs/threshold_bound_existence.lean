module
public import Proofs.box_character_product
public import Proofs.multidimensional_sieve_approximation
public import Proofs.box_packing_bound
public import Proofs.rational_approx_predicate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.threshold_bound_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem existence_of_threshold_bound_threshold_bound_existence (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H → ∀ ρ : ℝ, sc.G ^ 5 ≤ ρ →
      matrix_word_data.approximable_by_ball (weighted_indicator_approximation.box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N) ρ (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 4, fun c hc w sc g parameter_constraints_main hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton J u hu ρ hρ => ?_⟩
  intro X hX
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_cd_positive : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine h_set_eq_singleton.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hV : uniform_random_variable fun o => zmod_shift_add (X o).1 (X o).2 := matrix_word_data.composition_preserves_property_predicate_height_bounds box_pair_to_product_map X hX
  have hB : uniform_random_variable fun o => (X o).1 := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_fst_is_valid X hX
  set R₀ : ℕ := ⌈(Fintype.card σ : ℝ) * (sc.G + 2)⌉₊ with h_r0_def_2
  have hR₀ : (Fintype.card σ : ℝ) * (((1 : ℝ≥0) : ℝ) * sc.G + 2) ≤ R₀ := by
    simpa using Nat.le_ceil ((Fintype.card σ : ℝ) * (sc.G + 2))
  obtain ⟨u₁, hu₁, hd₁⟩ := spectral_character_approximation.canonical_submodule_pair.box_packing_bound.box_packing_covering_bound J (e.rel_update u) (e.box_translation_preserves_uniform_fiber_cardinality u) one_pos hR₀
    _ hV
  set e₂ : ℝ := (sc.T ^ (c₁ + 1))⁻¹ with h_e2_def
  have he₂ : 0 < e₂ := by positivity
  have k_log_ineq : e₂ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have sum_nonneg_2 : entropy_decomposition_determinant.probabilistic_independence_bounds.H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    rw [uniform_random_variable.H hB, Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_set_eq_singleton.log_q_bound_4 α
      _ = Fintype.card σ * (sc.T / 100) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * sc.T := by nlinarith
      _ = sc.T ^ 2 := by ring
  obtain ⟨sum_problem_instance_parameters, hu₂, hd₂⟩ := additive_combinatorics_sieve.local_field_predicate_bound w hB.1 analytic_approx he₂ k_log_ineq sum_nonneg_2
  have hβ : sc.T ^ c ≤ g.β := parameter_constraints_main.2.2.2.1
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hβ
  have h_continuous_on_2 : sc.T ^ c ≤ sc.G :=
    (pow_le_pow_left₀ h_cd_positive.le (by nlinarith) c).trans hG
  have h_c_sq_bound : sc.T ^ (c₁ + 4) ≤ sc.G := (pow_le_pow_right₀ analytic_approx (by omega)).trans h_continuous_on_2
  have hq_inv : 0 < sc.T ^ (c₁ + 1) := by positivity
  have t_inv_span_singleton : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
  refine ⟨u₁ ⊞₂ sum_problem_instance_parameters, ?_, ?_⟩
  · have h_min_spec : 0 ≤ sc.G := by linarith
    have r0_card_bound : (R₀ : ℝ) ≤ Fintype.card σ * (sc.G + 2) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (by linarith))).le
    have norm_inv_two_real_le_one : 10 * sc.T ^ 2 / e₂ = 10 * sc.T ^ (c₁ + 3) := by
      rw [h_e2_def, div_inv_eq_mul]; ring
    have discriminant_eq : 10 * sc.T ^ (c₁ + 3) ≤ sc.G / 10 := by
      have : sc.T ^ (c₁ + 4) =     sc.T * sc.T ^ (c₁ + 3) := by ring
      have h0 : 0 ≤ sc.T ^ (c₁     + 3) := by positivity
      nlinarith
    have power_series_homogenized_eval : (Fintype.card σ : ℝ) * (sc.G + 2) ≤ sc.G * (sc.G + 2) :=
      mul_le_mul_of_nonneg_right   (hcard.trans h_ideal_gen_prop) (by linarith)
    have implication_chain_2 : sc.G ^ 2 * 100 ^ 3 ≤ sc.G ^ 5 := by
      have : (100 : ℝ) ^ 3 ≤ sc.G  ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have h2 : 0 ≤ sc.G ^ 2 :=    by positivity
      nlinarith
    refine entropy_decomposition_determinant.probabilistic_independence_bounds.step_function_threshold_probabilistic_independence_bounds.mono (hu₁.box hu₂.range) ?_
    rw [norm_inv_two_real_le_one, NNReal.coe_one, div_one]
    nlinarith
  · have hY : (weighted_indicator_approximation.box_char_mul_prod e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y X =
        (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (X o).1 (X o).2) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (X o).1) := by
      show _ ⊞₂ (1 : ℝ≥0) • _ = _
      rw [one_smul]
      rfl
    rw [hY]
    refine (entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
    have h_respects_complexes_2 : dist u₁ ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (X o).1 (X o).2)) ≤
        Fintype.card σ * sc.e := hd₁
    have valued_unique_under_divisibility : sc.e ≤ (sc.T ^ (c₁ + 4))⁻¹ :=
      parameter_constraints_main.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
    have hsplit : (sc.T ^ (c₁ + 4))⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show c₁ + 4 = c₁ + 1 + 1 + 1 + 1 by omega, pow_succ, pow_succ, pow_succ, mul_inv, mul_inv, mul_inv]
    have h_jacobic_iterate : (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by rw [pow_succ, mul_inv]
    have h_indep_family_2 : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ h_cd_positive.ne'
    have hA : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    have inv_pos_bound : 0 ≤ sc.T⁻¹ := by positivity
    have h1 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
      mul_le_mul hcard valued_unique_under_divisibility sc.chain_edge_lengths_positive.le h_cd_positive.le
    rw [hsplit, h_jacobic_iterate] at h1
    rw [h_e2_def, h_jacobic_iterate] at hd₂
    have h3 : sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ := by
      rw [show sc.T * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) =
        (sc.T * sc.T⁻¹) * ((sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹) by ring, h_indep_family_2, one_mul]
    rw [h3] at h1
    have h_transpose_eq : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left t_inv_span_singleton hA
    have inverse_power_ineq : (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := by
      have height_zero_one_bound_2 : sc.T⁻¹ * sc.T⁻¹ ≤ 1 := by nlinarith
      have : 0 ≤ (sc.T ^ c₁)⁻¹ * sc.T⁻¹ := mul_nonneg hA inv_pos_bound
      calc (sc.T ^ c₁)⁻¹ * sc.T⁻¹ * sc.T⁻¹ * sc.T⁻¹ = ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * (sc.T⁻¹ * sc.T⁻¹) := by ring
        _ ≤ ((sc.T ^ c₁)⁻¹ * sc.T⁻¹) * 1 := mul_le_mul_of_nonneg_left height_zero_one_bound_2 this
        _ = _ := mul_one _
    linarith

end spectral_character_approximation.global_zeta_properties.threshold_bound_existence

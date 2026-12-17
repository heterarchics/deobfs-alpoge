module
public import Proofs.field_sieve_separation
public import Proofs.galois_field_decomposition
public import Proofs.weighted_diophantine_approx
public import Proofs.field_galois_approximation_bound
public import Proofs.scaled_vector_evasion
public import Proofs.rational_approximation_bound_2
public import Proofs.field_sieve_invariants
public import Proofs.field_theta_lift_decomposition
public import Proofs.field_theta_lift_bounds
public import Proofs.gauss_sum_modular_eq
public import Proofs.log_expression_bounds
public import Proofs.power_bound_estimates
public import Proofs.cone_module_approximation
public import Proofs.weighted_prime_exception

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

open Classical in
theorem galois_approximation_existence {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (hH : uniform_nonempty_property L) :
    ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c' sc g → w.monotone_predicate_le sc.ω →
      w.supported_by_K_only ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
      (N : ℕ) [NeZero N] (algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (signed_divisors : structured_data w sc g c' σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C),
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, |v| ≤ (k : ℤ) + 2 →
    ∃ z : w.W.M.F, w.finite_step_range_condition z ∧ is_step_function_matrix_step_filtration_foundations z (⌈2 * signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4⌉₊ + 4) ∧ w.conductor_sum z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.weight_exception_sum_bound (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
          w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E signed_divisors.V →
          dist (w.truncated_composition_in_kernel P z) (w.omega_is_good.cone_module_from_family P sc.n signed_divisors.b
            (update_add_multiple_additive_combinatorics_sieve E (none, signed_divisors.τ) (some (.inr signed_divisors.j), signed_divisors.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤
            g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, h_card_mul_le⟩ := hH 200
  refine ⟨3 * cH + 1001, by omega, ?_⟩
  intro w sc g h_hypothesis_4 hIn c_lt_length σ₀ σ₁ _ _ _ _ witt_vector_root_data hp_decomp _ _ _ _ N _ algebraic_closure_Q_in_C _ signed_divisors k hk v boolean_component_weight
  have h_field_setup : w.scaled_approximation_condition_field_sieve_construction cH sc g sc.T := (main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w (by omega) h_hypothesis_4).2
  obtain ⟨⟨he, -⟩, -, -, h_bound_114, hlo, hΛ, -, -, -⟩ := h_hypothesis_4.1
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx_3 : 1 ≤ sc.T := by linarith
  have h_pow_bound_10 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx_3 (by omega)) h_bound_114
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) h_pow_bound_10
  have beta_in_t : 100 ≤ g.β * sc.T := by nlinarith
  have h_product_ge_one : 1 ≤ g.β * sc.T := by linarith
  have h_kronecker_delta_eq_one := signed_divisors.beta_le_complexity
  have h_consistency := signed_divisors.masking_complexity_bound
  have h_sup_nonneg : 0 ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := by linarith
  have coe_to_nnreal : ((signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ)) = signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := Real.coe_toNNReal _ h_sup_nonneg
  have wronskian_valuation_bounds : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1001) := one_le_pow₀ h_product_ge_one
  have h_c_ge_1000 : 1000 ≤ 3 * cH + 1000 := by omega
  have hD1 : 1 ≤ Fintype.card w.D := w.card_D_ge_one
  have h_card_ge_one_2 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hD1
  have l_prime_exists : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_D_eq_finrank, ← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank ℚ L
  have h_n_inl : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ sc.T := by
    rw [Fintype.card_prod, l_prime_exists]; push_cast; linarith [signed_divisors.card]
  have card_pos_inst : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := Fintype.card_pos
  have cardinality_lower_bound : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) := by exact_mod_cast card_pos_inst
  have h_d_in_adjoin : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) signed_divisors.card
  have spec_map_comp_eq : 0 ≤ w.supported_by_K_only := le_trans (by positivity) w.card_D_le_bound
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by norm_num))
  have tau_upper_bound : sc.τ ≤ (sc.T ^ 1000)⁻¹ := tau_power_bound hT (by omega : 1000 ≤ 3 * cH + 1001) sc.chain_edge_lengths_positive he sc.tau_le_bound_2
  have h_card_bound_6 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.scaled_component_has P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1001) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h_product_ge_one (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have h_mem_z_2 : ∀ α, proper_analytic_action_data (field_theta_lift_bounds.integer_vector signed_divisors v α) := fun α => by
    cases α with
    | none => exact field_theta_lift_bounds.polynomial_y_is_valid signed_divisors v
    | some γ => exact signed_divisors.proper_action_2 γ
  have h_log_finrank_le : ∀ x : ℕ, 0 < x → (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T → (x : ℝ) ≤ Real.exp sc.T := by
    intro x hx h
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have h_last_bound_4 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
    have : Real.log x ≤ sc.T := le_trans (le_mul_of_one_le_left h_last_bound_4 h_card_ge_one_2) h
    exact (Real.log_le_iff_le_exp hx').1 this
  have monotone_y : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1001) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_product_ge_one (by omega : cH ≤ 3 * cH + 1001)) h.le
      linarith
  have h_stabilizer_bound : (algebraic_closure_Q_in_C (.inr signed_divisors.j) : ℝ) ≤ N := by
    have : (algebraic_closure_Q_in_C (.inr signed_divisors.j) : ℝ) ≤ algebraic_closure_Q_in_C (.inr signed_divisors.j) * sc.T ^ (3 * cH + 1001) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx_3)
    linarith [signed_divisors.h_galois_bound_3.1]
  have h_integral_valued_2 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (field_theta_lift_bounds.option_elim_nat N algebraic_closure_Q_in_C α : ℝ) := fun α => by
    cases α with
    | none => exact monotone_y _ (((signed_divisors.h_galois_bound_2 _).1).trans h_stabilizer_bound) (by positivity)
    | some γ => exact monotone_y _ (signed_divisors.h_galois_bound_2 γ).1 (by positivity)
  have integral_valued_denominator : ∀ α, (field_theta_lift_bounds.option_elim_nat N algebraic_closure_Q_in_C α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact h_log_finrank_le N (NeZero.pos N) signed_divisors.h_galois_bound_3.2
    | some γ => exact h_log_finrank_le _ (NeZero.pos _) (signed_divisors.h_galois_bound_2 γ).2
  have J : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc.ω i.2 (field_theta_lift_bounds.option_elim_nat N algebraic_closure_Q_in_C i.1) sc.n (signed_divisors.a i)
      (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹ (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun i =>
    Classical.choice (h_card_mul_le w i.2 sc g h_field_setup (signed_divisors.a i) (field_theta_lift_bounds.option_elim_nat N algebraic_closure_Q_in_C i.1) (signed_divisors.iterative_join i) (signed_divisors.consistent_weighting_4 i)
      (signed_divisors.le_one i) (h_integral_valued_2 i.1) (integral_valued_denominator i.1))
  have beta_ne_zero := g.beta_pos_x
  have h_lambda_nonneg_3 : (g.β * sc.T) ^ (3 * cH + 1000) ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ h_product_ge_one (by omega)) hΛ
  obtain ⟨-, ⟨y, hyR, -, h_transcendental_2⟩, -⟩ := w.main_approximation_product_indexed (δ := (sc.T ^ 200)⁻¹) J signed_divisors.iterative_join
    (field_theta_lift_bounds.integer_vector signed_divisors v) h_mem_z_2 (fun _ => 1) (fun _ => le_rfl)
    (N := Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) le_rfl card_pos_inst (one_le_pow₀ analytic_approx_3) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx_3)) (by positivity) (by positivity) hIn
    (field_theta_lift_bounds.cubic_log_bound_with_power_lambda hT one_le_exp_beta cardinality_lower_bound h_n_inl (Nat.cast_nonneg _) h_d_in_adjoin spec_map_comp_eq c_lt_length h_lambda_nonneg_3)
  simp only [one_mul] at h_transcendental_2
  have transpose_bound := main_construction_data_additive_combinatorics_sieve.structure_morphism_data.smul w signed_divisors.iterative_join h_transcendental_2 signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal
  have hy1 := IsRat.isRat_smul hyR signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal
  have hb : ∀ i, decreasing_truncated_sequence_prop sc.n (signed_divisors.b i) := fun i => decreasing_truncated_sequence_prop.smul (signed_divisors.iterative_join i) signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal
  have h_discrepancy_bound : (Fintype.card w.D : ℝ) * ((((k + 2) * algebraic_closure_Q_in_C (.inr signed_divisors.j) : ℕ)) : ℝ) / N ≤ 3 * (sc.T ^ 939)⁻¹ := by
    have h_log_height_nonneg_2 : (0 : ℝ) < algebraic_closure_Q_in_C (.inr signed_divisors.j) := by exact_mod_cast NeZero.pos _
    have hD0 : (0 : ℝ) < Fintype.card w.D := by linarith
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have h_sign_map : (algebraic_closure_Q_in_C (.inr signed_divisors.j) : ℝ) * sc.T ^ (3 * cH + 1000) ≤ N / Fintype.card w.D := by
      rw [le_div_iff₀ hD0]
      have h1 := signed_divisors.h_galois_bound_3.1
      have e1 : sc.T ^ (3 * cH + 1001) = sc.T ^ (3 * cH + 1000) * sc.T := pow_succ _ _
      rw [e1] at h1
      have hp : 0 ≤ (algebraic_closure_Q_in_C (.inr signed_divisors.j) : ℝ) * sc.T ^ (3 * cH + 1000) := by positivity
      calc (algebraic_closure_Q_in_C (.inr signed_divisors.j) : ℝ) * sc.T ^ (3 * cH + 1000) * Fintype.card w.D
          ≤ (algebraic_closure_Q_in_C (.inr signed_divisors.j) : ℝ) * sc.T ^ (3 * cH + 1000) * sc.T := mul_le_mul_of_nonneg_left h_d_in_adjoin hp
        _ = (algebraic_closure_Q_in_C (.inr signed_divisors.j) : ℝ) * (sc.T ^ (3 * cH + 1000) * sc.T) := by ring
        _ ≤ N := h1
    have h2 := ratio_power_bound_additive_combinatorics_sieve hT h_c_ge_1000 hk h_log_height_nonneg_2 h_sign_map
    have e : (Fintype.card w.D : ℝ) * ((((k + 2) * algebraic_closure_Q_in_C (.inr signed_divisors.j) : ℕ)) : ℝ) / N
        = ((k : ℝ) + 2) * algebraic_closure_Q_in_C (.inr signed_divisors.j) / (N / Fintype.card w.D) := by
      push_cast
      field_simp
    rw [e]
    exact h2
  have hsum : 2 * (sc.τ / 4) + Fintype.card w.D * ((((k + 2) * algebraic_closure_Q_in_C (.inr signed_divisors.j) : ℕ)) : ℝ) / N ≤
      (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := tau_w_combined_bound hT sc.tau_positive.le tau_upper_bound h_discrepancy_bound
    linarith
  have hmono : ∀ (P : Nat.Primes) {ε ε' : ℝ}
      (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n)) (V : Option (σ₀ ⊕ σ₁) → saturation_set → 𝓞 L),
      w.evasion_condition_field_sieve_construction_2 P sc.n ε E V → ε ≤ ε' → w.evasion_condition_field_sieve_construction_2 P sc.n ε' E V :=
    fun P _ _ E V h hle => ⟨h.1, fun α τ' => (h.2 α τ').trans hle⟩
  have h_derivation_rule := field_theta_lift_bounds.evaluation_nonvanishing_bound signed_divisors v boolean_component_weight
  have h_applied_3 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      w.evasion_condition_field_sieve_construction_2 P sc.n (sc.T ^ (4 * 200 + 4))⁻¹ E (fun α => w.twisted_module_map 1 (field_theta_lift_bounds.integer_vector signed_divisors v α)) := by
    intro P hP
    obtain ⟨E, hE⟩ := main_construction_data_additive_combinatorics_sieve.main_construction_exists_field_sieve_construction (by omega) h_hypothesis_4 hIn signed_divisors P hP
    exact ⟨_, hmono P _ _ (field_theta_lift_bounds.field_condition_update signed_divisors P sc.n v E hE h_derivation_rule) hsum⟩
  have h_red : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      proper_analytic_action_data (fun o i => E i o) → p_adic_norm_formula (w.omega_is_good.cone_module_from_family P sc.n signed_divisors.b E) ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T := by
    intro P hP E hE
    refine (w.omega_is_good.cone_norm_bound P (h_card_bound_6 P hP) hb (ϱ := signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal) (fun i μ _ => ?_) hE).trans ?_
    · show signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal * signed_divisors.a i 0 μ ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal
      exact mul_le_of_le_one_right (by positivity) (signed_divisors.le_one i 0 μ)
    · rw [coe_to_nnreal]
      apply mul_le_mul_of_nonneg_left _ h_sup_nonneg
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := h_card_bound_6 P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have h_diag : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
      have log_witness_bound : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_diag
      have h_last_bound_4 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left log_witness_bound (Nat.cast_nonneg _)) sc.log_bound_13
      have key := mul_le_mul h_n_inl hnl (mul_nonneg (Nat.cast_nonneg _) h_last_bound_4) valuation_subring_integral.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self valuation_subring_integral.le
  obtain ⟨h_approx_cond_3, h_shift_bound_6⟩ := c_times_le_inv_pow_19 hT h_n_inl
  obtain ⟨he1, hfin⟩ := combined_inverse_power_inequalities hT (Nat.cast_nonneg _) h_n_inl h_pow_bound_10 h_consistency
  obtain ⟨z, h_approx_10, h_step_filtration_3, h_fixed_point, -, hzy⟩ := w.main_approximation_existence_field_sieve_construction (ζ := sc.T) hb hy1 transpose_bound hIn
    (lt_of_le_of_lt h_approx_cond_3 h_shift_bound_6) h_applied_3 (fun P hP E hE => h_red P hP E (by convert hE)) (le_trans one_le_exp_beta h_kronecker_delta_eq_one) hT valuation_subring_integral.le le_rfl (by positivity)
    (by rw [coe_to_nnreal]; exact mul_le_of_le_one_right h_sup_nonneg he1)
  refine ⟨z, h_approx_10, h_step_filtration_3, ?_, ?_⟩
  · refine h_fixed_point.trans (hy1.ht.trans ?_)
    rw [coe_to_nnreal]
    refine le_trans (field_theta_lift_bounds.linear_log_bound_with_power hT one_le_exp_beta cardinality_lower_bound h_n_inl spec_map_comp_eq c_lt_length h_sup_nonneg h_consistency) ?_
    exact pow_le_pow_right₀ h_product_ge_one (by omega)
  ·
    refine prime_weight_structure.weight_exception_sum_bound.mono _ transpose_bound h_approx_cond_3 (fun P hP hQ E hE => ?_)
    have h_k_exists_3 := hmono P _ _ (field_theta_lift_bounds.field_condition_update signed_divisors P sc.n v E hE h_derivation_rule) hsum
    have hd := hQ _ h_k_exists_3
    change dist _ (w.omega_is_good.cone_module_from_family P sc.n signed_divisors.b _) ≤ _ at hd
    rw [field_theta_lift_bounds.modular_equality_fixed_n signed_divisors P (h_card_bound_6 P hP) E (by convert hE.1), coe_to_nnreal] at hd
    have hz' := hzy
    rw [coe_to_nnreal] at hz'
    calc dist (w.truncated_composition_in_kernel P z) (w.omega_is_good.cone_module_from_family P sc.n signed_divisors.b
          (update_add_multiple_additive_combinatorics_sieve E (none, signed_divisors.τ) (some (.inr signed_divisors.j), signed_divisors.τ) (v : ZMod ((P : ℕ) ^ sc.n))))
        ≤ dist (w.truncated_composition_in_kernel P z) (w.truncated_composition_in_kernel P (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • y)) + dist (w.truncated_composition_in_kernel P (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • y))
          (w.omega_is_good.cone_module_from_family P sc.n signed_divisors.b
            (update_add_multiple_additive_combinatorics_sieve E (none, signed_divisors.τ) (some (.inr signed_divisors.j), signed_divisors.τ) (v : ZMod ((P : ℕ) ^ sc.n)))) :=
          dist_triangle _ _ _
      _ ≤ dist z (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • y) +
          signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * (sc.T ^ 200)⁻¹ +
            (sc.T ^ 200)⁻¹) := add_le_add (w.projection_is_contraction_field_sieve_construction_3 P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end additive_combinatorics_sieve.Field.field_galois_approximation

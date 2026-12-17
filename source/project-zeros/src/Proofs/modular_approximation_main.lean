module

public import Proofs.p_adic_sieve_approximation
public import Proofs.extension_error_bounds
public import Proofs.rational_approximation_construction
public import Proofs.rational_approximation_core
public import Proofs.power_bound_estimates_3
public import Proofs.cone_module_bounds
public import Proofs.weighted_prime_exception_bound
public import Proofs.additive_sieve_properties
public import Proofs.additive_combinatorics_sieve_4
public import Proofs.row_ops_independence
public import Proofs.zmod_approximation_equidistribution
public import Proofs.event_probability_bounds
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

theorem main_approximation_with_modular_constraints (hH : uniform_nonempty_property) : ∃ c' : ℕ, 1 ≤ c' ∧ ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c' sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, decreasing_truncated_sequence_prop sc.n (a α)) → (∀ α, g.consistent_weighting (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (scaled_power_matrix : ℝ), g.β ≤ scaled_power_matrix → scaled_power_matrix ≤ g.β * sc.T ^ 2 →
    ∀ (N : ℕ) [NeZero N] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
      (X : product_finite_type → ZMod N) (T₀ : product_finite_type → witt_vector_root_data) (T₁ : product_finite_type → hp_decomp), uniform_random_variable (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (reindexed_Q : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (reindexed_Q β)] (U : ∀ β, product_finite_type → ZMod (reindexed_Q β)),
      (∀ β, uniform_random_variable (U β)) → (∀ a, measurable_wrt (U (.inl a)) T₀) → (∀ b, measurable_wrt (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ reindexed_Q β ∧ (reindexed_Q β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun ω β => E β ω) ∧
        ∀ β, probability_x (fun ω => E β ω ≠ slice_by_fixed_q _ (lift_vec_to_O (U β)) ω) ≤ sc.τ / 4) →
      (reindexed_Q (.inr j) : ℝ) * sc.T ^ c' ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (k : ℕ), (k : ℝ) ≤ sc.T ^ 61 →
    ∀ v : ℤ, 0 ≤ v → v ≤ k + 2 →
    ∃ z : w.A.M.F, w.A.finite_step_range_condition z ∧ is_step_function_matrix_step_filtration_foundations z (⌈2 * scaled_power_matrix * sc.T ^ 4⌉₊ + 4) ∧ w.d.D z ≤ (g.β * sc.T) ^ c' ∧
      sc.ω.weight_exception_sum_bound (sc.T ^ 190)⁻¹ fun P =>
        ∀ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
          valid_modular_assignment (sc.τ / 4) E (fun α => α.elim (lift_vec_to_O X) fun β => lift_vec_to_O (U β)) →
          dist (w.A.field_map P z) (w.cone_module_from_family P sc.n (fun α m μ => scaled_power_matrix.toNNReal * a α m μ)
            (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ := by
  obtain ⟨cH, h_card_mul_le⟩ := hH 200
  refine ⟨3 * cH + 1000, by omega, ?_⟩
  intro w sc g parameter_constraints_main σ₀ σ₁ _ _ _ _ j hcard a hst bound_second hle scaled_power_matrix h_kronecker_delta_eq_one h_consistency N _ witt_vector_root_data hp_decomp _ _ _ _ X T₀ T₁ h_norm_le_t
    reindexed_Q _ U hU h_bound_56 extension_defect hQb h_poly_comb_prop h_sign_map prod_le_exp_sum k hk v cons_le_sum_pairs h_val_lt_one_4
  have h_field_setup_2 : integral_section_main cH sc g sc.T := (main_hypothesis_bundle_main_sieve_estimate.mono (by omega) parameter_constraints_main).2
  obtain ⟨⟨he, -⟩, -, -, h_bound_122, hlo, hΛ, -, -, -⟩ := parameter_constraints_main
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have h_pow_bound_17 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx (by omega)) h_bound_122
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) h_pow_bound_17
  have beta_in_t : 100 ≤ g.β * sc.T := by nlinarith
  have h_product_ge_one : 1 ≤ g.β * sc.T := by linarith
  have h_sup_nonneg : 0 ≤ scaled_power_matrix := by linarith
  have coe_to_nnreal : ((scaled_power_matrix.toNNReal : ℝ)) = scaled_power_matrix := Real.coe_toNNReal _ h_sup_nonneg
  have wronskian_valuation_bounds_2 : 1 ≤ (g.β * sc.T) ^ (3 * cH + 1000) := one_le_pow₀ h_product_ge_one
  have h_c_ge_1000 : 1000 ≤ 3 * cH + 1000 := by omega
  have hN1 : 1 ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
  have h_one_le_n_2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast hN1
  have hinv : (sc.T ^ 1000)⁻¹ ≤ (sc.T ^ (4 * 200 + 4))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num))
  have tau_upper_bound : sc.τ ≤ (sc.T ^ 1000)⁻¹ := tau_power_bound hT h_c_ge_1000 sc.chain_edge_lengths_positive he sc.tau_le_bound_2
  have h_scaling : sc.τ / 4 ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    have := sc.tau_positive_2
    linarith
  have h_diag : ∀ P ∈ sc.ω.S, (P : ℝ) ≤ sc.Y := fun P hP => (sc.scaled_component_has P hP).2
  have h_card_bound_8 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := by
    intro P hP
    have h1 := (sc.scaled_component_has P hP).1
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ (3 * cH + 1000) := by
      calc g.β * sc.T = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h_product_ge_one (by omega)
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith
    exact_mod_cast this
  have monotone_y : ∀ x : ℝ, sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) ≤ x → 0 ≤ x →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ x := by
    intro x hx hx0
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_product_ge_one (by omega : cH ≤ 3 * cH + 1000)) h.le
      linarith
  let V : product_finite_type → ℤ := fun ω => v * lift_vec_to_O (U (.inr j)) ω
  let X' : product_finite_type → ZMod N := shift_label X V
  let q : Option (σ₀ ⊕ σ₁) → ℕ := fun α => α.elim N reindexed_Q
  have hq : ∀ α, NeZero (q α) := fun α => by
    cases α with
    | none => exact (inferInstance : NeZero N)
    | some β => exact (inferInstance : NeZero (reindexed_Q β))
  let Z : ∀ α, product_finite_type → ZMod (q α) := fun α =>
    Option.rec (motive := fun α => product_finite_type → ZMod (q α)) X' (fun β => U β) α
  obtain ⟨h_det_unit, h_indep_family_2, indep_pair_prob⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := X) (E' := shifted_pair T₀ T₁)).mp h_norm_le_t
  have h_shifted_pair_meas : measurable_wrt V (shifted_pair T₀ T₁) := fun ω ω' h => by
    have := extension_defect j ω ω' (congrArg Prod.snd h)
    simp only [V, lift_vec_to_O, this]
  have h_sieve_params : Indep X V := Indep.mono indep_pair_prob (fun _ _ h => h) h_shifted_pair_meas
  have hX' : uniform_random_variable X' ∧ Indep X' (shifted_pair T₀ T₁) := by
    have h_div : measurable_wrt (shifted_pair (shifted_pair T₀ T₁) (U (.inr j))) (shifted_pair T₀ T₁) :=
      fun ω ω' h => Prod.ext h (extension_defect j ω ω' (congrArg Prod.snd h))
    have h1 : Indep X (shifted_pair (shifted_pair T₀ T₁) (U (.inr j))) := Indep.mono indep_pair_prob (fun _ _ h => h) h_div
    have h2 := Indep.rel_update h_det_unit h1 (fun z => Equiv.addRight (((v * ((z.2).val : ℤ) : ℤ)) : ZMod N))
    exact ⟨h2.1, Indep.mono h2.2 (fun _ _ h => h) (fun ω ω' h => congrArg Prod.fst h)⟩
  have h_mem_z : ∀ α, uniform_random_variable (Z α) := fun α => by
    cases α with
    | none => exact hX'.1
    | some β => exact hU β
  have h_stabilizer_bound : (reindexed_Q (.inr j) : ℝ) ≤ N := by
    have : (reindexed_Q (.inr j) : ℝ) ≤ reindexed_Q (.inr j) * sc.T ^ (3 * cH + 1000) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx)
    linarith
  have h_integral_valued : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ (q α : ℝ) := fun α => by
    cases α with
    | none => exact monotone_y _ (((hQb _).1).trans h_stabilizer_bound) (by positivity)
    | some β => exact monotone_y _ (hQb β).1 (by positivity)
  have integral_valued_denominator : ∀ α, (q α : ℝ) ≤ Real.exp sc.T := fun α => by
    cases α with
    | none => exact prod_le_exp_sum
    | some β => exact (hQb β).2
  have J : ∀ α, w.approximation_structure_field_sieve_construction sc.ω (q α) sc.n (a α) (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ 200)⁻¹
      (sc.T ^ (4 * 200 + 4))⁻¹ (sc.T ^ 200)⁻¹ := fun α =>
    Classical.choice (h_card_mul_le w sc g h_field_setup_2 (a α) (q α) (hst α) (bound_second α) (hle α) (h_integral_valued α) (integral_valued_denominator α))
  have beta_ne_zero := g.beta_pos_x
  obtain ⟨-, ⟨y, hyR, -, h_transcendental⟩, -⟩ := w.main_approximation_product_indexed (δ := (sc.T ^ 200)⁻¹) J hst Z h_mem_z (fun _ => 1)
    (fun _ => le_rfl) (N := Fintype.card (Option (σ₀ ⊕ σ₁))) le_rfl hN1 (one_le_pow₀ analytic_approx) (by positivity)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)) (by positivity) (by positivity)
    (log_weighted_polynomial_bound hT one_le_exp_beta h_one_le_n_2 hcard (one_le_pow₀ analytic_approx) (beta_power_dominance hT one_le_exp_beta hΛ))
  simp only [one_mul] at h_transcendental
  have transpose_bound := main_construction_data_additive_combinatorics_sieve.approximation_property_def_field_sieve_construction.smul w hst h_transcendental scaled_power_matrix.toNNReal
  have hy1 := IsRat.smul w.f_prime_additive hyR scaled_power_matrix.toNNReal
  have hb : ∀ α, decreasing_truncated_sequence_prop sc.n (fun m μ => scaled_power_matrix.toNNReal * a α m μ) := fun α => decreasing_truncated_sequence_prop.smul (hst α) scaled_power_matrix.toNNReal
  have h_lift_in_v : ∀ β, measurable_wrt (lift_vec_to_O (U β)) (shifted_pair T₀ T₁) := fun β ω ω' h => by
    cases β with
    | inl b =>
      have := h_bound_56 b ω ω' (congrArg Prod.fst h)
      simp only [lift_vec_to_O, this]
    | inr b =>
      have := extension_defect b ω ω' (congrArg Prod.snd h)
      simp only [lift_vec_to_O, this]
  have h_applied_2 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun o α => E α o) ∧
      ∀ α, probability_x (fun o => E α o ≠ slice_by_fixed_q _ (lift_vec_to_O (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
    intro P hP
    obtain ⟨E, trunc_error_bound, sorted_enumeration_tail⟩ := h_poly_comb_prop P hP
    have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    have h_find_spec : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 (h_diag P hP) _
    have log_height_nonneg : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_find_spec
    have hm : (P : ℕ) ^ sc.n ≤ N := by
      have h1 : sc.Y ^ sc.n ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (3 * cH + 1000) := le_mul_of_one_le_right log_height_nonneg wronskian_valuation_bounds_2
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ N := by linarith [(hQb (.inr j)).1]
      exact_mod_cast this
    obtain ⟨E', proper_analytic_data_20, h_eval_nonzero_2, h_error_bounds⟩ := exists_extension_with_error_bounds (Z := shifted_pair T₀ T₁) h_indep_family_2.1 hm hX'.1 hX'.2
      (V := fun β => lift_vec_to_O (U β)) h_lift_in_v trunc_error_bound
    refine ⟨E', proper_analytic_data_20, fun α => ?_⟩
    cases α with
    | none =>
      exact h_error_bounds.trans ((fraction_inverse_power_bound hT h_c_ge_1000 (by positivity) h_find_spec wronskian_valuation_bounds_2 (hQb (.inr j)).1 h_sign_map).trans hinv)
    | some β => exact (h_eval_nonzero_2 β).trans ((sorted_enumeration_tail β).trans h_scaling)
  have h_red : ∀ P ∈ sc.ω.S, ∀ E : Option (σ₀ ⊕ σ₁) → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun o α => E α o) →
      norm_from_origin (w.cone_module_from_family P sc.n (fun α m μ => scaled_power_matrix.toNNReal * a α m μ) E) ≤ scaled_power_matrix * sc.T := by
    intro P hP E hE
    refine (w.cone_norm_bound P (h_card_bound_8 P hP) hb (ϱ := scaled_power_matrix.toNNReal) (fun α μ _ => ?_) hE).trans ?_
    · exact mul_le_of_le_one_right (by positivity) (hle α 0 μ)
    · rw [coe_to_nnreal]
      apply mul_le_mul_of_nonneg_left _ h_sup_nonneg
      have hP1 : (1 : ℝ) ≤ (P : ℕ) := by
        have := h_card_bound_8 P hP
        exact_mod_cast (by omega : 1 ≤ (P : ℕ))
      have log_witness_bound : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (h_diag P hP)
      have h_last_bound_3 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
      have hnl : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T :=
        le_trans (mul_le_mul_of_nonneg_left log_witness_bound (Nat.cast_nonneg _)) sc.log_bound_34
      have key := mul_le_mul hcard hnl (mul_nonneg (Nat.cast_nonneg _) h_last_bound_3) valuation_subring_integral.le
      calc Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * sc.n * Real.log ((P : ℕ) : ℝ))
          ≤ Real.sqrt (sc.T * sc.T) := Real.sqrt_le_sqrt (by rw [mul_assoc]; exact key)
        _ = sc.T := Real.sqrt_mul_self valuation_subring_integral.le
  obtain ⟨h_approx_cond_14, h_shift_bound_3⟩ := c_times_le_inv_pow_19 hT hcard
  obtain ⟨he1, hfin⟩ := combined_inverse_power_inequalities hT (Nat.cast_nonneg _) hcard h_pow_bound_17 h_consistency
  obtain ⟨z, h_approx_15, h_step_filtration_2, h_fixed_point_3, -, hzy⟩ := w.main_approximation_existence_field_sieve_construction (ζ := sc.T) hb hy1 transpose_bound (lt_of_le_of_lt h_approx_cond_14 h_shift_bound_3) h_applied_2
    h_red (le_trans one_le_exp_beta h_kronecker_delta_eq_one) hT valuation_subring_integral.le le_rfl (by positivity) (by rw [coe_to_nnreal]; exact mul_le_of_le_one_right h_sup_nonneg he1)
  refine ⟨z, h_approx_15, h_step_filtration_2, ?_, ?_⟩
  · refine h_fixed_point_3.trans (hy1.ht.trans ?_)
    rw [coe_to_nnreal]
    refine le_trans (mul_le_mul_of_nonneg_left (weighted_sum_log_bound_additive_combinatorics_sieve hT one_le_exp_beta h_one_le_n_2 hcard (one_le_pow₀ analytic_approx)) h_sup_nonneg) ?_
    exact weighted_product_power_bound hT one_le_exp_beta h_sup_nonneg h_consistency
  ·
    have h_decomp_component_4 : ∀ o, |((V o : ℤ) : ℝ)| ≤ ((k : ℝ) + 2) * reindexed_Q (.inr j) := fun o => by
      have h1 : ((U (.inr j) o).val : ℝ) ≤ reindexed_Q (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have hv' : (v : ℝ) ≤ k + 2 := by exact_mod_cast h_val_lt_one_4
      have h_map_ne_zero_4 : (0 : ℝ) ≤ v := by exact_mod_cast cons_le_sum_pairs
      have h0 : (0 : ℝ) ≤ v * ((U (.inr j) o).val : ℝ) := mul_nonneg h_map_ne_zero_4 (Nat.cast_nonneg _)
      simp only [V, lift_vec_to_O]
      push_cast
      rw [abs_of_nonneg h0]
      exact mul_le_mul hv' h1 (Nat.cast_nonneg _) (by positivity)
    have hw := exceptional_set_degree_bound h_det_unit h_sieve_params h_decomp_component_4
    have hw' := ratio_power_bound_additive_combinatorics_sieve hT h_c_ge_1000 hk (by exact_mod_cast (NeZero.pos (reindexed_Q (.inr j)))) h_sign_map
    have hsum := tau_w_combined_bound hT sc.tau_positive_2.le tau_upper_bound (le_trans hw hw')
    refine prime_weight_structure.weight_exception_sum_bound.mono _ transpose_bound h_approx_cond_14 (fun P _ hQ E hE => ?_)
    let E'' := update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (v : ZMod ((P : ℕ) ^ sc.n))
    have proper_analytic_action_14 : uniform_random_variable (fun o α => E'' α o) := by
      have h := entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb.independence_add_right hE.1 (α := none) (γ := some (.inr j)) (by simp) isUnit_one
        (v : ZMod ((P : ℕ) ^ sc.n))
      have e : E'' = Function.update E none
          (fun o => 1 * E none o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (some (.inr j)) o) := by
        simp only [E'', update_add_multiple_additive_combinatorics_sieve, one_mul]
      rw [e]
      exact h
    have prob_bad_le : ∀ α, probability_x (fun o => E'' α o ≠ slice_by_fixed_q _ (lift_vec_to_O (Z α)) o) ≤ (sc.T ^ (4 * 200 + 4))⁻¹ := by
      intro α
      cases α with
      | none =>
        have s2 := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union
          (A := fun o => E (some (.inr j)) o ≠ slice_by_fixed_q _ (lift_vec_to_O (U (.inr j))) o ∨ lift_vec_to_O X' o ≠ lift_vec_to_O X o + V o)
          (B := fun o => E (some (.inr j)) o ≠ slice_by_fixed_q _ (lift_vec_to_O (U (.inr j))) o)
          (C := fun o => lift_vec_to_O X' o ≠ lift_vec_to_O X o + V o) (fun o h1 h2 h3 => h3.elim h1 h2)
        have s1 := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.measure_subadditivity_union
          (A := fun o => E'' none o ≠ slice_by_fixed_q _ (lift_vec_to_O X') o)
          (B := fun o => E none o ≠ slice_by_fixed_q _ (lift_vec_to_O X) o)
          (C := fun o => E (some (.inr j)) o ≠ slice_by_fixed_q _ (lift_vec_to_O (U (.inr j))) o ∨ lift_vec_to_O X' o ≠ lift_vec_to_O X o + V o)
          (fun o hB hC hA => by
            push Not at hB hC
            apply hA
            simp only [E'', update_add_multiple_additive_combinatorics_sieve, Function.update_self, slice_by_fixed_q] at hB hC ⊢
            rw [hB, hC.1, hC.2]
            simp only [V]
            push_cast
            ring)
        have choice_2_aI1_n1_le_k0_2T : probability_x (fun o => E none o ≠ slice_by_fixed_q _ (lift_vec_to_O X) o) ≤ sc.τ / 4 := hE.2 none
        have choice_a_n1_bound : probability_x (fun o => E (some (.inr j)) o ≠ slice_by_fixed_q _ (lift_vec_to_O (U (.inr j))) o) ≤ sc.τ / 4 := hE.2 (some (.inr j))
        show probability_x (fun o => E'' none o ≠ slice_by_fixed_q _ (lift_vec_to_O X') o) ≤ _
        exact le_trans s1 (le_trans (add_le_add choice_2_aI1_n1_le_k0_2T (le_trans s2 (add_le_add choice_a_n1_bound le_rfl))) hsum)
      | some β =>
        have e : E'' (some β) = E (some β) := by
          simp only [E'', update_add_multiple_additive_combinatorics_sieve]
          exact Function.update_of_ne (Option.some_ne_none β) _ _
        show probability_x (fun o => E'' (some β) o ≠ slice_by_fixed_q _ (lift_vec_to_O (U β)) o) ≤ _
        rw [e]
        exact (hE.2 (some β)).trans h_scaling
    have hd := hQ E'' proper_analytic_action_14 prob_bad_le
    have hz' := hzy
    rw [coe_to_nnreal] at hd hz'
    calc dist (w.A.field_map P z) (w.cone_module_from_family P sc.n (fun α m μ => scaled_power_matrix.toNNReal * a α m μ) E'')
        ≤ dist (w.A.field_map P z) (w.A.field_map P (scaled_power_matrix.toNNReal • y)) +
          dist (w.A.field_map P (scaled_power_matrix.toNNReal • y)) (w.cone_module_from_family P sc.n (fun α m μ => scaled_power_matrix.toNNReal * a α m μ) E'') :=
          dist_triangle _ _ _
      _ ≤ dist z (scaled_power_matrix.toNNReal • y) + scaled_power_matrix * (41 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (sc.T ^ 200)⁻¹ +
          (sc.T ^ 200)⁻¹) := add_le_add (restriction_is_contraction P z _) hd
      _ ≤ g.β * (sc.T ^ 190)⁻¹ := by linarith

end additive_combinatorics_sieve

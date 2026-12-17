module

public import Proofs.zmod_tuple_bijections
public import Proofs.product_metric_correlation_bound
public import Proofs.eigenvalue_window_sieve
public import Proofs.admissibility_rescaling
public import Proofs.modular_decay_bound
public import Proofs.shear_matrix_equidistribution
public import Proofs.independent_pairing_ops
public import Proofs.convex_finsum_properties
public import Proofs.kernel_equivariance_local
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.admissible_density_projection
public import Proofs.uniform_random_var_equiv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.bilinear_vanishing

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem filter_bilinear_form_vanishing (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    ∀ (X₀ : product_finite_type → lifted_state 𝓔 N) (D : product_finite_type → (is_norm_on_R2 κ m → ZMod N₁)) (B' : product_finite_type → ultrametric_germ_davenport (κ := κ) Q),
      uniform_random_variable (fun o => (X₀ o, D o, B' o)) →
      inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
            (fun o => zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 (B' o) (X₀ o)) (D o)))
               (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => shift_by_integer_modulus 1 (B' o) (X₀ o))) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 ∧
      inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
            (fun o => zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 (B' o) (X₀ o)) (D o)))
               (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₀) = 0 ∧
      inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
            (fun o => zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 (B' o) (X₀ o)) (D o)))
               (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (fun o => shift_by_integer_modulus 1 (B' o) (X₀ o)) X₀)) =
        inner_product_form ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
                            (fun o => zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 (B' o) (X₀ o)) (D o)))
          (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => shift_by_integer_modulus 1 (B' o) (X₀ o))) := by
  classical
  obtain ⟨cF, mono_bound_result⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.modular_decay_bound hH 100
  refine ⟨10, cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq Q _ hQ h_log_eq J N₁ _ h_divides hN₁ X₀ D B' hU
  have hε := hS.ε_pos
  obtain ⟨q₀, h_q0, h_q0_prime_bound, h_q_prime_2⟩ : ∃ q₀ : ℕ, q₀.Prime ∧ 4 / ε ≤ q₀ ∧ (q₀ : ℝ) ≤ 10 / ε := by
    have hn : ⌈4 / ε⌉₊ ≠ 0 := by
      have : 0 < 4 / ε := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) < p := by exact_mod_cast hlt
      linarith
    · have h1 : (⌈4 / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (p : ℝ) ≤ 2 * ⌈4 / ε⌉₊ := by exact_mod_cast hle
      have h3 : 2 ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [hS.epsilon_upper_bound_one_over_hundred]
      have h4 : (10 : ℝ) / ε = 2 * (4 / ε) + 2 / ε := by ring
      linarith
  have graded_ring_prop : ∀ α : is_norm_on_R2 κ m, spectral_character_approximation.smooth_number_approximation.diophantine_approximation_triple cF sc g q₀ (i₀ - kl) (kl + uniform_zero_bound) m (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) N :=
    fun α => spectral_character_approximation.diophantine_approximation_2.main_diophantine_approximation_bound_diophantine_approximation_5 hE hS (by norm_num) (by omega) h_q0 h_q0_prime_bound h_q_prime_2 α
  have h_t_upper : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_t_upper
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.epsilon_upper_bound_one_over_hundred]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (cF + 100) := le_self_pow₀ analytic_approx (by omega)
    have h4 := hS.n_at_least_eight
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) h_t_upper
    have reduction_coordinate_height_dichotomy : sc.T ^ (cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have half_n_le_bound : (N : ℝ) / 2 ≤ pairwise_ord_bounded := by
    obtain ⟨omega_singleton⟩ : Nonempty product_finite_type := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.kappa_threshold]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : is_norm_on_R2 κ m := (⟨0, hκ'⟩, 0)
    let e := (X₀ omega_singleton).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have complex_sign_to_zmod2 : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := h_lifted_eval_bound (e, fun _ => 0) α₁
    have h2 := h_lifted_eval_bound (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
    simp only [lifted_eval, ZMod.val_zero, complex_sign_to_zmod2] at h1 h2
    push_cast [Nat.cast_sub hN1] at h1 h2
    set z : ℤ := (e : is_norm_on_R2 κ m → ℤ) α₁
    rcases le_or_gt 0 z with hz | hz
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
      have h3 := le_abs_self ((N : ℝ) * z + ((N : ℝ) - 1))
      have h4 : (0 : ℝ) ≤ N * z := by positivity
      linarith
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [add_zero] at h1
      have h3 := neg_le_abs ((N : ℝ) * z)
      have h4 : (N : ℝ) * z ≤ -N := by nlinarith
      linarith
  have h_sign_map : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans h_divides (le_trans ?_ (hQ i))
    have h2 : (2 : ℝ) ≤ sc.T ^ (cF + 100) :=
      le_trans (le_trans (by norm_num) h_t_upper) (le_self_pow₀ analytic_approx (by omega))
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) = (N / 2) * 2 := by ring
      _ ≤ pairwise_ord_bounded * sc.T ^ (cF + 100) := mul_le_mul half_n_le_bound h2 (by norm_num) (by linarith)
  have log_p_le_bound : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (h_log_eq i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have h_qm_pow_bound : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ N₁ := by
    have eval_sum_result : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.epsilon_upper_bound_one_over_hundred]
    have q_zero_le_ten_over_eps : (q₀ : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by push_cast; exact h_q_prime_2
    have h1 : (q₀ : ℝ) ^ m ≤ (((10 : ℕ) : ℝ) / ε) ^ r :=
      le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) q_zero_le_ten_over_eps m) (pow_le_pow_right₀ eval_sum_result hS.m_le_r)
    have h2 : sc.T ^ cF ≤ sc.T ^ (cF + 100) := pow_le_pow_right₀ analytic_approx (by omega)
    refine le_trans ?_ hN₁
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h_le_submodule : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ sc.T := by
    have hΘ := hS.hundred_le_Theta
    have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by
      simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.theta_power_le_threshold
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have reduction_coordinate_height_dichotomy : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  let B'' : product_finite_type → ultrametric_germ_davenport (κ := κ) Q := fun o => shift_by_integer_modulus 1 (B' o) (X₀ o)
  have hU' : uniform_random_variable (shifted_pair B' (shifted_pair X₀ D)) := by
    let e : lifted_state 𝓔 N × ((is_norm_on_R2 κ m → ZMod N₁) × ultrametric_germ_davenport (κ := κ) Q) ≃ ultrametric_germ_davenport (κ := κ) Q × (lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact matrix_word_data.composition_preserves_property_predicate_height_bounds (bijective_implies_surjective_on_fintype e.bijective) _ hU
  have hV : uniform_random_variable (shifted_pair B'' (shifted_pair X₀ D)) := by
    have h := uniform_random_variable.add_shift hU' (fun p : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * lifted_eval 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : ultrametric_germ_davenport (κ := κ) Q))
    exact h
  obtain ⟨h_indep_pair_14, hXD, h_indep_result⟩ := (indep_pair_iff_probabilistic_independence_bounds_3).1 hV
  obtain ⟨probabilistic_indep_2, h_dual_deriv_2, h_proper_analytic_5⟩ := (indep_pair_iff_probabilistic_independence_bounds_3).1 hXD
  have h_indep_mono_2 : Indep B'' D := h_indep_result.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h; exact h.2)
  have indep_b_double_prime : Indep B'' X₀ := h_indep_result.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h; exact h.1)
  have indep_shifted_pair_2 : Indep X₀ (shifted_pair B'' D) := (Indep.associativity_x h_indep_result h_proper_analytic_5).2
  have shifted_proper_action : uniform_random_variable (shifted_pair B'' D) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨h_indep_pair_14, h_dual_deriv_2, h_indep_mono_2⟩
  let F : ∀ α : is_norm_on_R2 κ m, approximation_data_field_sieve_construction w (ZMod (Q α.2)) := fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction
  let canonical_truncated_mf : product_finite_type → ultrametric_germ_davenport (κ := κ) Q := fun o => zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have canonical_lift_data : uniform_random_variable canonical_truncated_mf := by
    have h := uniform_random_variable.add_shift shifted_proper_action (fun d : is_norm_on_R2 κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : ultrametric_germ_davenport (κ := κ) Q))
    exact ((indep_pair_iff_probabilistic_independence_bounds_3).1 h).1
  set f := (approximation_data_field_sieve_construction.iInf_mem_x F).Y canonical_truncated_mf with h_def_f
  have hfN : is_nonpositive_on_special_set f := zero_norm_implies_special_property ((approximation_data_field_sieve_construction.iInf_mem_x F).mean canonical_truncated_mf canonical_lift_data)
  have h_stabilizer_fixed_point_7 : stabilizer_of_coloring (shifted_pair B'' D) f := stabilizer_of_coloring.mono ((approximation_data_field_sieve_construction.iInf_mem_x F).fix canonical_truncated_mf canonical_lift_data) (fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h
    simp only [canonical_truncated_mf, h.1, h.2])
  have log_l_bound : Loc X₀ := probabilistic_indep_2.1
  have h_log_le_4 : Loc B'' := h_indep_pair_14.1
  have h_inner_product_zero_4 : inner_product_form f (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X₀) = 0 :=
    spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance.independent_random_variables_orthogonal indep_shifted_pair_2.symm hfN h_stabilizer_fixed_point_7 (W_Z_satisfies_predicate (W := w.A.toadmissible_structure_entropy_decomposition_determinant) log_l_bound)
  have h_witness_60 : stabilizer_of_coloring (shifted_pair B'' D) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B'') := stabilizer_of_coloring.mono (W_Z_satisfies_predicate (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_log_le_4)
    (fun ω ω' h => by simp only [shifted_pair, Prod.mk.injEq] at h; exact h.1)
  have inner_prod_shift_eq : inner_product_form f (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B'' X₀)) = inner_product_form f (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B'') := by
    rw [(indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) indep_b_double_prime).1, op_commutativity, inner_symm_normed_cone_structure,
      convex_finset_sum_and_digit_independence.inner_bary_indep indep_shifted_pair_2 (loc_implies_of_construction (W := w.A.toadmissible_structure_entropy_decomposition_determinant) log_l_bound) (W_Z_satisfies_predicate (W := w.A.toadmissible_structure_entropy_decomposition_determinant) log_l_bound)
        h_witness_60 h_stabilizer_fixed_point_7, inner_symm_normed_cone_structure]
  have h_morphism_eval_4 : ∀ α (B₀ : product_finite_type → ZMod (Q α.2)) (Y₀ : product_finite_type → ZMod N₁), uniform_random_variable (shifted_pair B₀ Y₀) →
      inner_product_form ((F α).Y (shift_label B₀ (lift_vec_to_O Y₀))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ Y₀ hu
    obtain ⟨hR, h_continuous_on_2, hp, mem_iunion_witness, h_lift_mem_span, exp_nilpotent_intertiner, hmn, hst, padic_val_bound, hon, hsupp, -, -⟩ := graded_ring_prop α
    exact mono_bound_result w sc g hR h_continuous_on_2 q₀ hp mem_iunion_witness (i₀ - kl) (kl + uniform_zero_bound) h_lift_mem_span exp_nilpotent_intertiner (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) m hmn hst padic_val_bound hon
      hsupp N₁ h_qm_pow_bound (Q α.2) (h_sign_map α.2) (log_p_le_bound α.2) (J α) B₀ Y₀ hu
  have h_inner_prod_zero_3 := spectral_character_approximation.diophantine_approximation_2.correlation_bound_sum_over_sigma w F (N := N₁) (B := B'') (E := X₀) (Ξ := D) hV
    (fun _ _ => (0 : ℤ)) h_morphism_eval_4
  have trans_basis_struct : (fun ω α => B'' ω α + ((((0 : ℤ) + (((D ω α).val : ℤ) : ℤ)) : ℤ) : ZMod (Q α.2))) = canonical_truncated_mf := by
    funext ω α
    simp [canonical_truncated_mf, zmod_shift_add]
  rw [trans_basis_struct] at h_inner_prod_zero_3
  have h_inner_bound_5 : inner_product_form f (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B'') ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by
    refine h_inner_prod_zero_3.trans ?_
    have h1 : (Fintype.card (is_norm_on_R2 κ m) : ℝ) * (sc.T ^ 100)⁻¹ ≤ sc.T⁻¹ := by
      rw [mul_inv_le_iff₀ (by positivity)]
      rw [show sc.T ^ 100 = sc.T * sc.T ^ 99 by ring, ← mul_assoc, inv_mul_cancel₀ valuation_subring_integral.ne', one_mul]
      exact h_le_submodule.trans (le_self_pow₀ analytic_approx (by norm_num))
    refine h1.trans ?_
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  exact ⟨h_inner_bound_5, h_inner_product_zero_4, inner_prod_shift_eq⟩

end spectral_character_approximation.Filter.bilinear_vanishing

module

public import Proofs.lipschitz_sieve_bounds
public import Proofs.linear_form_bound
public import Proofs.modular_points_distance
public import Proofs.modular_approximation
public import Proofs.bounded_injective_residues
public import Proofs.complex_inequality_bounds
public import Proofs.sieve_approximation_bounds_3
public import Proofs.diagonal_height_counting
public import Proofs.sieve_quality_invariants
public import Proofs.scaled_coeff_approx
public import Proofs.projection_nonexpansive_b_vanishing
public import Proofs.numerical_power_bounds
public import Proofs.log_polynomial_bound
public import Proofs.weighted_prime_exception
public import Proofs.continuous_lub_embedding_2
public import Proofs.poly_exp_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations polynomial_exponential_bounds

theorem apply_equiv_x (h : uniform_nonempty_property) : main_separation_property := by
  obtain ⟨c', b_comp_c_le_one, hL⟩ := main_approximation_with_modular_constraints h
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g sieve_card_bound q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard a hst hti hle matrix_entrywise_analytic_analytic_matrix_implicit_function lo hi h_bound_param h_bound_21 term_sytkvn hlh h_hi_le_g_beta_t_sq h_ratio_in_oval hint sieve_nonzero_cond
    N _ witt_vector_root_data hp_decomp _ _ _ _ X T₀ T₁ h_diff_in_ideal h_one_le_norm h_norm_le_t algebraic_closure_Q_in_C _ U hU hU₀ hU₁ hQb hE h_sign_map hN u u' h_u_le_pow13 hu hu' V₀ V₀' v_bound h_15
    term_zzwcgh h_deriv_arg x x' hx hx'
  have mono_estimates : parameter_constraints_main_result_estimates c' sc g := parameter_constraints_main_result_estimates.mono (by omega) sieve_card_bound
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have : NeZero (q₀ : ℕ) := ⟨q₀.prop.ne_zero⟩
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans sieve_card_bound.2.2.2.1
  obtain ⟨k, k_def⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have t_pow_le_k : sc.T ^ 60 ≤ k := k_def ▸ Nat.le_ceil _
  have h_ceil_t_pow_bound : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos valuation_subring_integral 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ (by linarith)
    rw [k_def]; linarith only [h1, h2, h3]
  have k_at_least_three : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, t_pow_le_k, hT]
    exact_mod_cast this
  have h_remaining_27 := implies_weight_compatibility_properties_sieve_bilinear_intersection_axioms.log_polynomial_bound_log_polynomial_estimate hT (Nat.cast_nonneg k) h_ceil_t_pow_bound (Nat.cast_nonneg ((q₀ : ℕ))) hq₀
  obtain ⟨cN, ul, c_injective, hcb, h_fifth_comp, log_norm_sub_log_two, h_bound_101, h_last_component_34⟩ :=
    existence_of_bounded_injective_residues sc.ω (T := sc.T ^ 2) (by nlinarith) k (q₀ : ℕ) (u := u) (u' := u')
      (by rw [← Int.cast_abs]; nlinarith only [hu, hT]) (by rw [← Int.cast_abs]; nlinarith only [hu', hT]) h_remaining_27
  have h_product_ge_one : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta (by linarith)
  have log_height_nonneg_2 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := prime_weight_structure.weight_sum_equals_one sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.scaled_component_has P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  have h_galois_bound_5 : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ algebraic_closure_Q_in_C β ∧ (algebraic_closure_Q_in_C β : ℝ) ≤ Real.exp sc.T := fun β =>
    ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_product_ge_one (by omega)) (by positivity)) (hQb β).1,
      (hQb β).2⟩
  have h_stabilizer_bound : (algebraic_closure_Q_in_C (.inr j) : ℝ) * sc.T ^ c' ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (Nat.cast_nonneg _)) h_sign_map
  have almost_every := fun v : Fin k => hL w sc g mono_estimates σ₀ σ₁ j hcard a hst hti hle matrix_entrywise_analytic_analytic_matrix_implicit_function h_bound_param h_bound_21 N witt_vector_root_data hp_decomp X T₀ T₁ h_norm_le_t algebraic_closure_Q_in_C U
    hU hU₀ hU₁ h_galois_bound_5 hE h_stabilizer_bound hN k h_ceil_t_pow_bound (cN v) (by linarith [(hcb v).1]) (hcb v).2.1
  choose z h_approx_10 hzint h_fixed_point h_z_prop_2 using almost_every
  let D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k :=
    { g := fun v => foldr_update (cN v)
      det := fun v => by simp [foldr_update, Matrix.det_fin_two]
      reduced_matrix_construction := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply c_injective
        simp [foldr_update] at hc
        exact_mod_cast hc.symm
      z := z
      R := fun _ => ⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4⌉₊ + 4
      int := hzint }

  set V : Option (σ₀ ⊕ σ₁) → saturation_set → ℤ := fun α => α.elim (inv_apply_2 X) fun β => inv_apply_2 (U β) with h_eval_3
  set b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0 := fun α m μ => matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal * a α m μ with b_def_3
  set poly_bounded_at : ℝ := g.β * sc.T ^ 2 with h_homogeneous_approx_2
  set R₀ : ℕ := ⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4⌉₊ + 4 with h_r0_def
  have h_sup_nonneg : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function := g.beta_pos_x.le.trans h_bound_param
  obtain ⟨h_approx_nonneg, submatrix_from_rows, h_bound_product_2, he₁, e1_eq_max, h_r0_upper_bound, transfer_prop_a, h_beta_times_t_ge_ten, h_inequalities⟩ := auxiliary_inequalities_collection (c := 2000 * (c' + 100)) (by omega) hT
    sieve_card_bound.2.2.2.1 h_sup_nonneg h_bound_21 sc.chain_edge_lengths_positive sieve_card_bound.1.1 h_hi_le_g_beta_t_sq t_pow_le_k
  have one_le_exp_beta : 1 ≤ g.β := by
    obtain ⟨-, -, -, h_bound_114, -⟩ := sieve_card_bound
    exact (one_le_pow₀ (by linarith)).trans h_bound_114
  have h_exp_lt_lo : g.β * Real.exp (g.K * g.η) < sc.lo := by
    obtain ⟨-, -, k_eta_bound, -, h_extracted, -⟩ := sieve_card_bound
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt one_le_exp_beta (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left k_eta_bound g.beta_pos_x.le
      _ < (g.β * sc.T) ^ (2000 * (c' + 100)) := lt_self_pow₀ h1 (by omega)
      _ ≤ sc.lo := h_extracted
  have eval2_homogeneous_scaling_compatible_embedding_lifting := scaled_coefficient_properties hst hti hle (h_lo_nonneg := sc.lo) h_sup_nonneg one_le_exp_beta h_exp_lt_lo
  have hb : ∀ α, decreasing_truncated_sequence_prop sc.n (b α) := by
    exact eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_b_le_approx : ∀ α m μ, (b α m μ : ℝ) ≤ poly_bounded_at := by
    exact fun α m μ => (eval2_homogeneous_scaling_compatible_embedding_lifting.2.1 α m μ).trans h_bound_21
  have hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    exact eval2_homogeneous_scaling_compatible_embedding_lifting.2.2
  have prime_lower_bound : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := by
    exact fun P hP => (sc.scaled_component_has P hP).1
  have norm_eq_self_2 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.scaled_component_has P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.log_bound_13
  have hsg := scaled_difference_bounds (n := sc.n) (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (Sum.inr j)) (poly_bounded_at := poly_bounded_at) (lo := lo) (hi := hi)
    (lt_of_lt_of_le g.beta_pos_x h_bound_param) h_hi_le_g_beta_t_sq (by omega) transfer_prop_a hint sieve_nonzero_cond
  have h_b_monotone : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ := by
    exact hsg.1
  have third_component_4 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.1
  have h_nonzero_implies : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ poly_bounded_at ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.2
  have loc_instance_2 : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact h_norm_le_t.1.comp (fun t => ((t.1).val : ℤ))
    | some β => exact (hU β).1.comp (fun t => (t.val : ℤ))
  have evasion_condition : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ sc.n), valid_modular_assignment (sc.τ / 4) E V := by
    exact extend_encoding_with_optional_branch (by omega) sieve_card_bound j h_norm_le_t hU₀ hU₁ hQb hE h_sign_map
  have h_pow_bound_10 : sc.T ^ (100 * c' + 10000) ≤ g.β :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) sieve_card_bound.2.2.2.1
  have upper_bound_le_iter : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ h_product_ge_one (by omega)) sieve_card_bound.2.2.2.2.2.1
  have he : sc.e ≤ (sc.T ^ (100 * c' + 10000))⁻¹ :=
    sieve_card_bound.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)))
  have obtain_result : sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
  have h_pow_le_13 : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.scale_bound
  have last_component_5 : ∀ (u₁ : ℤ) (V₁ : saturation_set → ℤ) (y : w.A.M.F), Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T → (∀ v, cN v ≠ u₁) →
      sc.ω.weight_exception_sum_bound (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁) →
      Loc V₁ → probability_x (fun ω => V₁ ω ≠ inv_apply_2 X ω + u₁ * inv_apply_2 (U (.inr j)) ω) ≤ sc.τ / 4 →
      w.good_reduction_element sc a (fun α => α.elim V₁ fun β => inv_apply_2 (U β)) y →
      dist ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u₁ : ℚ), 1)).is_rat_of) (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • y) ≤
        3 * (g.β * (sc.T ^ 190)⁻¹ + matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e) + 2 * poly_bounded_at * sc.T ^ 2 / k + 10 := by
    intro u₁ V₁ y hu₁ h_u_mem injective_mod_p hV₁ h_intro_100 hy
    exact main_approximation_bound_polynomial_exponential_bounds w sc g j hst hT h_pow_bound_10 upper_bound_le_iter h_bound_param h_bound_21 h_hi_le_g_beta_t_sq hcard h_ceil_t_pow_bound k_at_least_three (by funext α m μ; rfl) hb h_b_le_approx hsupp
      prime_lower_bound norm_eq_self_2 h_b_monotone third_component_4 rfl (fun β => rfl) loc_instance_2 evasion_condition c_injective log_norm_sub_log_two D h_r0_def (fun v => rfl) (fun v => rfl) h_approx_10
      h_fixed_point h_z_prop_2 u₁ V₁ y hu₁ h_u_mem injective_mod_p hV₁ h_intro_100 hy
  have h_almost_every : sc.ω.weight_exception_sum_bound (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u) :=
    prime_weight_structure.weight_exception_sum_bound.mono _ h_last_component_34 le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).1⟩
  have h_ae_def : sc.ω.weight_exception_sum_bound (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u') :=
    prime_weight_structure.weight_exception_sum_bound.mono _ h_last_component_34 le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).2⟩
  have moller_column_decomposition := last_component_5 u V₀ x (by rw [← Int.cast_abs]; exact hu) (fun v => (hcb v).2.2.1) h_almost_every v_bound term_zzwcgh hx
  have modular_difference_expression_derivative := last_component_5 u' V₀' x' (by rw [← Int.cast_abs]; exact hu') (fun v => (hcb v).2.2.2) h_ae_def h_15 h_deriv_arg hx'
  obtain ⟨weighted_matrix_sum, matrix_sum_def⟩ : ∃ weighted_matrix_sum : ℕ, weighted_matrix_sum = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have h_beta_over_t_pow : g.β / sc.T ^ 10 ≤ weighted_matrix_sum := matrix_sum_def ▸ Nat.le_ceil _
  have h_weighted_sum_le : (weighted_matrix_sum : ℝ) ≤ g.β / sc.T ^ 10 + 1 := matrix_sum_def ▸ (Nat.ceil_lt_add_one (by linarith only [h_beta_times_t_ge_ten])).le
  have h_fourth_component : 1 ≤ weighted_matrix_sum := by
    have : (1 : ℝ) ≤ weighted_matrix_sum := by linarith only [h_beta_over_t_pow, h_beta_times_t_ge_ten]
    exact_mod_cast this
  have h_nonneg_expr_4 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := div_nonneg (by positivity) sc.ω.h_lambda_positive.le
  have neg_eps_mem : sc.ω.weight_exception_sum_bound ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective fun v => (cN v : ZMod (P : ℕ)) :=
    prime_weight_structure.weight_exception_sum_bound.mono _ h_last_component_34 (le_add_of_nonneg_left (inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _))) fun P _ hP => hP.1
  have ae_condition : ∀ v, sc.ω.weight_exception_sum_bound ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
        valid_modular_assignment (sc.τ / 4) E (fun α => α.elim (inv_apply_2 X) fun β => inv_apply_2 (U β)) →
        dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P sc.n (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a)
          (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ :=
    fun v => prime_weight_structure.weight_exception_sum_bound.mono _ (h_z_prop_2 v) (le_add_of_nonneg_right h_nonneg_expr_4) fun P _ hP => hP
  have witness_exists_2 : integrated q₀ D.prime_power_vanishing (u : ZMod (q₀ : ℕ)) weighted_matrix_sum ≤ g.β ^ 2 * sc.T ^ 40 :=
    main_variance_bound_additive_combinatorics_sieve_2 w sc g b_comp_c_le_one sieve_card_bound q₀ hq₀ j hcard a hst hti hle h_bound_param h_bound_21 term_sytkvn hlh h_hi_le_g_beta_t_sq h_ratio_in_oval hint sieve_nonzero_cond X T₀ T₁
      h_diff_in_ideal h_one_le_norm h_norm_le_t U hU hU₀ hU₁ hQb hE h_sign_map hN k_def cN c_injective (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) ul h_fifth_comp log_norm_sub_log_two
      h_bound_101 rfl neg_eps_mem D (fun v => rfl) (fun v => rfl) h_approx_10 h_fixed_point ae_condition matrix_sum_def _
  have eval_linear_fiber_at_infinity : ∀ u₁ : ℤ, (∀ v, cN v ≠ u₁) → D.bounded_prime_predicate ((u₁ : ℚ), 1) := by
    intro u₁ hu₁
    refine ⟨by simp [Prod.ext_iff], fun v boolean_component_weight => hu₁ v ?_⟩
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, D, foldr_update] at boolean_component_weight
    exact_mod_cast (by linarith : (cN v : ℚ) = u₁)
  have bilinear_form_sub_left := dist_bound_congruent_points q₀ D (by omega) (R₀ := R₀) (fun v => le_rfl) h_fourth_component (h_u_le_pow13.symm.dvd)
    (eval_linear_fiber_at_infinity u fun v => (hcb v).2.2.1) (eval_linear_fiber_at_infinity u' fun v => (hcb v).2.2.2)
  have hnum := complex_inequality_bound_additive_combinatorics_sieve_2 (β := g.β) (T := sc.T) (matrix_entrywise_analytic_analytic_matrix_implicit_function := matrix_entrywise_analytic_analytic_matrix_implicit_function) (poly_bounded_at := poly_bounded_at) (e := sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R₀ := R₀) (Ord := integrated q₀ D.prime_power_vanishing (u : ZMod (q₀ : ℕ)) weighted_matrix_sum) (k := k) (q := weighted_matrix_sum) hT h_inequalities le_rfl h_approx_nonneg submatrix_from_rows h_bound_product_2
    he₁ e1_eq_max t_pow_le_k h_beta_over_t_pow h_weighted_sum_le (Nat.cast_nonneg _) h_r0_upper_bound (z_function_nonneg _ _ _ _) witness_exists_2
  have hmid : dist ((w.A.pl q₀).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u : ℚ), 1)).is_rat_of))
      ((w.A.pl q₀).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u' : ℚ), 1)).is_rat_of)) ≤
      √(4 * (8 * weighted_matrix_sum * R₀ + 4 * (R₀ + 1) * integrated q₀ D.prime_power_vanishing (u : ZMod (q₀ : ℕ)) weighted_matrix_sum / (weighted_matrix_sum * k) + 20 * (R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by exact_mod_cast bilinear_form_sub_left))
  calc dist ((w.A.pl q₀).nonunit_iff_valuation_lt_one (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x)) ((w.A.pl q₀).nonunit_iff_valuation_lt_one (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x'))
      ≤ dist ((w.A.pl q₀).nonunit_iff_valuation_lt_one (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x)) ((w.A.pl q₀).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u : ℚ), 1)).is_rat_of)) +
        dist ((w.A.pl q₀).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u : ℚ), 1)).is_rat_of))
          ((w.A.pl q₀).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u' : ℚ), 1)).is_rat_of)) +
        dist ((w.A.pl q₀).nonunit_iff_valuation_lt_one ((k : ℝ≥0)⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((u' : ℚ), 1)).is_rat_of)) ((w.A.pl q₀).nonunit_iff_valuation_lt_one (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x')) :=
        dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by
        have e1 := (entropy_decomposition_determinant.theory_with_continuous_lub.is_lipschitz_continuous_lub_embedding (w.A.pl q₀) _ _).trans ((dist_comm _ _).le.trans moller_column_decomposition)
        have e2 := (entropy_decomposition_determinant.theory_with_continuous_lub.is_lipschitz_continuous_lub_embedding (w.A.pl q₀) _ _).trans modular_difference_expression_derivative
        linarith

end additive_combinatorics_sieve

module

public import Proofs.zmod_tuple_bijections
public import Proofs.product_metric_correlation_bound
public import Proofs.eigenvalue_window_sieve
public import Proofs.admissibility_rescaling
public import Proofs.scaled_scheme_existence
public import Proofs.modular_decay_bound
public import Proofs.tower_shift_distance_bound
public import Proofs.shifted_convolution_bound
public import Proofs.weighted_integral_cone
public import Proofs.product_metric_decomp
public import Proofs.cone_tendsto_product_dist
public import Proofs.good_regime_eventual_bounds
public import Proofs.independent_family_props
public import Proofs.finset_sum_pair_ops
public import Proofs.entropy_sieve_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section



namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem main_approximation_bound_sieve_constructions_3 (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (B' : product_finite_type → ultrametric_germ_davenport (κ := κ) Q) (X : product_finite_type → lifted_state 𝓔 N), uniform_random_variable (shifted_pair B' X) →
      dist ((project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
        ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B' o) (X o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤
        zmod_equidistribution_main.sieve_decay_power sc 5 := by
  classical
  obtain ⟨vec_to_int, h_jacket_instance⟩ := spectral_character_approximation.smooth_number_approximation.scaled_scheme_construction.lift_junction_with hH 100
  obtain ⟨cF, mono_bound_result⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.modular_decay_bound hH 100
  refine ⟨10, vec_to_int + cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq Q _ hQ h_log_eq J B' X hU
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
  have h_graded_ring_bound : ∀ α : is_norm_on_R2 κ m, spectral_character_approximation.smooth_number_approximation.diophantine_approximation_triple vec_to_int sc g q₀ (i₀ - kl) (kl + uniform_zero_bound) m (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) N :=
    fun α => spectral_character_approximation.diophantine_approximation_2.main_diophantine_approximation_bound_diophantine_approximation_5 hE hS (by norm_num) (by omega) h_q0 h_q0_prime_bound h_q_prime_2 α
  have graded_ring_prop : ∀ α : is_norm_on_R2 κ m, spectral_character_approximation.smooth_number_approximation.diophantine_approximation_triple cF sc g q₀ (i₀ - kl) (kl + uniform_zero_bound) m (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) N :=
    fun α => spectral_character_approximation.diophantine_approximation_2.main_diophantine_approximation_bound_diophantine_approximation_5 hE hS (by norm_num) (by omega) h_q0 h_q0_prime_bound h_q_prime_2 α
  have h_t_upper : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_t_upper
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_continuous_3 : sc.T ^ 100 ≤ sc.T ^ (vec_to_int + cF + 100) := pow_le_pow_right₀ analytic_approx (by omega)
  have h_sc_lower_bound : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans h_t_upper (le_self_pow₀ analytic_approx (by norm_num)))
    rw [h1]; nlinarith [pow_pos valuation_subring_integral 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.epsilon_upper_bound_one_over_hundred]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (vec_to_int + cF + 100) := le_self_pow₀ analytic_approx (by omega)
    have h4 := hS.n_at_least_eight
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) h_t_upper
    have reduction_coordinate_height_dichotomy : sc.T ^ (vec_to_int + cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (vec_to_int + cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have half_n_le_bound : (N : ℝ) / 2 ≤ pairwise_ord_bounded := by
    obtain ⟨omega_singleton⟩ : Nonempty product_finite_type := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.kappa_threshold]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : is_norm_on_R2 κ m := (⟨0, hκ'⟩, 0)
    let e := (X omega_singleton).1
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
  have h_sign_map : ∀ i, (N : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans ?_ (hQ i)
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) * sc.T ^ 10 = (N / 2) * (2 * sc.T ^ 10) := by ring
      _ ≤ pairwise_ord_bounded * sc.T ^ (vec_to_int + cF + 100) := by
        apply mul_le_mul half_n_le_bound (h_sc_lower_bound.trans h_continuous_3) (by positivity) (by linarith)
  have log_p_le_bound : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (h_log_eq i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have hκ : 0 < κ := by
    rw [hS.kappa_threshold]
    exact Nat.ceil_pos.2 (by positivity)
  let α₀ : is_norm_on_R2 κ m := (⟨0, hκ⟩, 0)
  choose hG he hJ' Q₂ h_q2_exists hQ₂ h_log_split h_compat_4 using fun α : is_norm_on_R2 κ m =>
    h_jacket_instance w sc g q₀ (i₀ - kl) (kl + uniform_zero_bound) m (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) N (h_graded_ring_bound α) (Q α.2) (h_sign_map α.2) (log_p_le_bound α.2) (J α)
  have : ∀ α, NeZero (Q₂ α) := h_q2_exists
  let sc' := spectral_character_approximation.smooth_number_approximation.scaled_scheme_construction.reduce_scale sc 100 (hG α₀) (he α₀)
  let J' : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc' (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) := fun α => (hJ' α).choose
  have j_prime_exists : ∀ α, (J' α).Y = (J α).Y := fun α => (hJ' α).choose_spec
  let J₂ : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc' (Q₂ α) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) := fun α => (h_compat_4 α).some
  obtain ⟨I, hI⟩ : Loc (shifted_pair B' X) := hU.1
  obtain ⟨D, JD, hdisj, h_dual_deriv_2, h_surjective_3⟩ := exists_power_r_divisors (∀ α : is_norm_on_R2 κ m, ZMod (Q₂ α)) I
  have h_mem_ideal_3 : Indep (shifted_pair B' X) D :=
    indep_of_disjoint_index_sets hI (independent_family_measure.is_implies_depends_on_independent_family_measure_3 h_surjective_3) hdisj
  have hB' : uniform_random_variable B' := ((indep_pair_iff_probabilistic_independence_bounds_3).1 hU).1
  have hX : uniform_random_variable X := ((indep_pair_iff_probabilistic_independence_bounds_3).1 hU).2.1
  have hB'X : Indep B' X := ((indep_pair_iff_probabilistic_independence_bounds_3).1 hU).2.2
  have h_pow_le_pow_29 : uniform_random_variable (shifted_pair (shifted_pair B' X) D) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨hU, h_dual_deriv_2, h_mem_ideal_3⟩
  have h_cubic : uniform_random_variable fun ω => (B' ω, X ω, D ω) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (bijective_implies_surjective_on_fintype (Equiv.prodAssoc _ _ _).bijective) _ h_pow_le_pow_29
  let ι : ultrametric_germ_davenport (κ := κ) Q → ∀ α : is_norm_on_R2 κ m, ZMod (Q₂ α) := fun b α => (((b α).val : ℤ) : ZMod (Q₂ α))
  let B'' : product_finite_type → ∀ α : is_norm_on_R2 κ m, ZMod (Q₂ α) := fun ω => D ω + ι (B' ω)
  let F : ∀ α : is_norm_on_R2 κ m, approximation_data_field_sieve_construction w (ZMod (Q α.2)) := fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction
  let F₂ : ∀ α : is_norm_on_R2 κ m, approximation_data_field_sieve_construction w (ZMod (Q₂ α)) := fun α => (J₂ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction
  let V : product_finite_type → ultrametric_germ_davenport (κ := κ) Q := fun o => shift_by_integer_modulus 1 (B' o) (X o)
  let V₂ : product_finite_type → ∀ α : is_norm_on_R2 κ m, ZMod (Q₂ α) := fun ω α => D ω α + ((((B' ω α).val : ℤ) + lifted_eval 𝓔 N (X ω) α : ℤ) : ZMod (Q₂ α))
  have deriv_u_eq_one : uniform_random_variable V := matrix_word_data.composition_preserves_property_predicate_height_bounds shift_map_is_bijective (shifted_pair B' X) hU
  have proper_analytic_data_21 : uniform_random_variable V₂ := by
    have h1 : uniform_random_variable (shifted_pair D (shifted_pair B' X)) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨h_dual_deriv_2, hU, h_mem_ideal_3.symm⟩
    have h2 := uniform_random_variable.add_shift h1 (fun p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N => fun α : is_norm_on_R2 κ m =>
      ((((p.1 α).val : ℤ) + lifted_eval 𝓔 N p.2 α : ℤ) : ZMod (Q₂ α)))
    exact ((indep_pair_iff_probabilistic_independence_bounds_3).1 h2).1
  set a := (approximation_data_field_sieve_construction.iInf_mem_x F).Y V with a_norm_sq
  set a₂ := (approximation_data_field_sieve_construction.iInf_mem_x F₂).Y V₂ with h_a2_def
  have ha : a.step_mean = 0 := (approximation_data_field_sieve_construction.iInf_mem_x F).mean V deriv_u_eq_one
  have bilinear_form_add_left_pointwise_product_bilinear_shift : stabilizer_of_coloring (shifted_pair B' X) a := stabilizer_of_coloring.mono ((approximation_data_field_sieve_construction.iInf_mem_x F).fix V deriv_u_eq_one) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [V, h.1, h.2])
  have ha₂ : a₂.step_mean = 0 := (approximation_data_field_sieve_construction.iInf_mem_x F₂).mean V₂ proper_analytic_data_21
  have stabilizer_shifted_pair_3 : stabilizer_of_coloring (shifted_pair (fun ω => D ω + ι (B' ω)) X) a₂ := stabilizer_of_coloring.mono ((approximation_data_field_sieve_construction.iInf_mem_x F₂).fix V₂ proper_analytic_data_21) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    funext α
    have h1 := congrFun h.1 α
    simp only [V₂, ι, Pi.add_apply] at h1 ⊢
    push_cast at h1 ⊢
    rw [← add_assoc, ← add_assoc, h1, h.2])
  have hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.2
    show Real.log (Q₂ α) ≤ 4 * sc.T
    linarith [h_log_split α]
  have rational_submodule_ext : ∀ α : is_norm_on_R2 κ m, pairwise_ord_bounded / (Q α.2 : ℝ) ≤ 1 / 8 := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos]
    have z_sub_x_ne_zero : (8 : ℝ) ≤ sc.T ^ (vec_to_int + cF + 100) := le_trans (le_trans (by norm_num) h_t_upper) (le_self_pow₀ analytic_approx (by omega))
    have := hQ α.2
    nlinarith
  have moller_character_formula := spectral_character_approximation.diophantine_approximation_2.dist_bound_shifted_modular_sum w J' J₂ (fun α => hQ₂ α) hcard h_cubic (fun x α => lifted_eval 𝓔 N x α)
    (fun x α => h_lifted_eval_bound x α) rational_submodule_ext
  have hA : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
      (fun ω α => B' ω α + ((lifted_eval 𝓔 N (X ω) α : ℤ) : ZMod (Q α.2))) = a := by
    show approximation_data_field_sieve_construction.max_of_equivariance_maps _ _ = approximation_data_field_sieve_construction.max_of_equivariance_maps _ _
    unfold approximation_data_field_sieve_construction.max_of_equivariance_maps
    congr 1
    funext α
    show (J' α).Y _ = (J α).Y _
    rw [j_prime_exists α]
    congr 1
    funext ω
    simp [V, shift_by_integer_modulus]
  rw [hA] at moller_character_formula
  have h_morphism_eval_4 : ∀ α (B₀ : product_finite_type → ZMod (Q α.2)) (X₀ : product_finite_type → ZMod N), uniform_random_variable (shifted_pair B₀ X₀) →
      inner_product_form ((F α).Y (shift_label B₀ (lift_vec_to_O X₀))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, h_continuous_on_2, hp, mem_iunion_witness, h_lift_mem_span, exp_nilpotent_intertiner, hmn, hst, padic_val_bound, hon, hsupp, h_rat_between, -⟩ := graded_ring_prop α
    exact mono_bound_result w sc g hR h_continuous_on_2 q₀ hp mem_iunion_witness (i₀ - kl) (kl + uniform_zero_bound) h_lift_mem_span exp_nilpotent_intertiner (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α) m hmn hst padic_val_bound hon
      hsupp N h_rat_between (Q α.2) (h_sign_map α.2) (log_p_le_bound α.2) (J α) B₀ X₀ hu
  have h_inner_prod_zero_3 := spectral_character_approximation.diophantine_approximation_2.correlation_bound_sum_over_sigma w F (N := N) (B := B') (E := fun ω => (X ω).1)
    (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) h_morphism_eval_4
  have hV : (fun ω α => B' ω α + (((N : ℤ) * ((X ω).1 : is_norm_on_R2 κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = V := by
    funext ω α
    simp [V, shift_by_integer_modulus, lifted_eval]
  rw [hV] at h_inner_prod_zero_3
  have h_norm_bound_13 := spectral_character_approximation.jacobian_chart_compatibility_lifting.distance_bound_with_tower_shift w.A h_cubic ι ha bilinear_form_add_left_pointwise_product_bilinear_shift ha₂ stabilizer_shifted_pair_3 moller_character_formula h_inner_prod_zero_3
  have h_aeval_eq_map : (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X = preserves_truncation X (a ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') := by
    unfold project_shifted_filter
    rw [spectral_character_approximation.approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj _ B' X hU]
    simp only [matrix_word_data.perturbed_element_construction, matrix_word_data.preimage_2, approximation_data_field_sieve_construction.preimage_2, one_smul]
    rfl
  rw [h_aeval_eq_map, dist_comm]
  refine h_norm_bound_13.2.2.trans ?_
  have hΘ := hS.hundred_le_Theta
  have h_le_submodule : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by
      simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (vec_to_int + cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.theta_power_le_threshold
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have reduction_coordinate_height_dichotomy : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have sum_nonneg_2 : H B' ≤ sc.T ^ 2 := by
    rw [uniform_random_variable.H hB']
    have hc : (Fintype.card (ultrametric_germ_davenport (κ := κ) Q) : ℝ) = ∏ α : is_norm_on_R2 κ m, (Q α.2 : ℝ) := by
      simp [ultrametric_germ_davenport, Fintype.card_pi, ZMod.card]
    rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    calc ∑ α : is_norm_on_R2 κ m, Real.log (Q α.2) ≤ ∑ _α : is_norm_on_R2 κ m, sc.T / 2 :=
          Finset.sum_le_sum fun α _ => log_p_le_bound α.2
      _ = (Fintype.card (is_norm_on_R2 κ m) : ℝ) * (sc.T / 2) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_inv_t_le_one : sc'.e ≤ (sc.T ^ 21)⁻¹ := by
    show ((4 * sc.T) ^ (100 + 1))⁻¹ ≤ (sc.T ^ 21)⁻¹
    apply inv_anti₀ (by positivity)
    calc sc.T ^ 21 ≤ sc.T ^ (100 + 1) := pow_le_pow_right₀ analytic_approx (by norm_num)
      _ ≤ (4 * sc.T) ^ (100 + 1) := pow_le_pow_left₀ valuation_subring_integral.le (by linarith) _
  have h_loc_component : sc'.τ ≤ (sc.T ^ 84)⁻¹ := by
    show sc.τ ≤ (sc.T ^ 84)⁻¹
    have h_e2_nonneg : sc.e ≤ (sc.T ^ 20)⁻¹ := by
      have h0 := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.2.2
      have h_pow_le_pow_48 : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by
        rw [← Real.rpow_natCast]
        norm_num
      rwa [Real.rpow_neg valuation_subring_integral.le, h_pow_le_pow_48] at h0
    have hq : sc.e / sc.T ≤ (sc.T ^ 21)⁻¹ := by
      rw [div_le_iff₀ valuation_subring_integral]
      calc sc.e ≤ (sc.T ^ 20)⁻¹ := h_e2_nonneg
        _ = (sc.T ^ 21)⁻¹ * sc.T := by
          rw [show sc.T ^ 21 = sc.T ^ 20 * sc.T from pow_succ _ _, mul_inv, mul_assoc, inv_mul_cancel₀ valuation_subring_integral.ne',
            mul_one]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
      _ ≤ ((sc.T ^ 21)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) hq 4
      _ = (sc.T ^ 84)⁻¹ := by rw [inv_pow, ← pow_mul]
  have pairwise_ord_bounded_nonneg : 0 < pairwise_ord_bounded := by linarith
  have hy0 : ∀ α : is_norm_on_R2 κ m, 0 ≤ pairwise_ord_bounded / (Q α.2 : ℝ) := fun α => div_nonneg pairwise_ord_bounded_nonneg.le (Nat.cast_nonneg _)
  have hy : ∀ α : is_norm_on_R2 κ m, pairwise_ord_bounded / (Q α.2 : ℝ) ≤ (sc.T ^ 100)⁻¹ := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have := hQ α.2
    nlinarith
  have hfin := spectral_character_approximation.diophantine_approximation_2.sum_sqrt_inequality_bound (fun α : is_norm_on_R2 κ m => pairwise_ord_bounded / (Q α.2 : ℝ)) h_t_upper sc'.chain_edge_lengths_positive.le h_inv_t_le_one sc'.tau_positive_2.le h_loc_component hy0 hy
    h_le_submodule sum_nonneg_2
  exact hfin

end spectral_character_approximation.Filter

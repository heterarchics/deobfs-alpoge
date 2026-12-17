module

public import Proofs.multidimensional_sieve_approximation
public import Proofs.box_character_product
public import Proofs.modular_approximation_bounds
public import Proofs.outer_measure_shift_bounds
public import Proofs.arithmetic_param_inequalities
public import Proofs.approximate_linear_combination
public import Proofs.cone_construction_properties
public import Proofs.perm_group_action_commutes
public import Proofs.rational_approximation_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.approximation_error_bound_3

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties spectral_character_approximation.global_zeta_properties.weighted_indicator_approximation
open spectral_character_approximation.global_zeta_properties.measure_shift_bounds

open Classical in
theorem main_approximation_theorem_approximation_error_bound_2 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ B : product_finite_type → Box Q, uniform_random_variable B →
      w.approximation_sequence ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y B) (sc.G ^ 2) (sc.G ^ 4) (sc.T ^ c₁)⁻¹ ∧
      sc.ω.weight_exception_sum_bound (sc.T ^ c₁)⁻¹ fun P => ∀ (h_card_bound_8 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), valid_modular_assignment sc.τ E (fun α => lift_vec_to_O fun o => B o α) →
          dist (w.A.field_map P ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y B))
            ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
              (fun π => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ (sc.T ^ c₁)⁻¹ := by
  refine ⟨4 * (c₁ + 3), ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.chain_edge_lengths_positive
  have h_ramification_tower : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
  have h_pow_pos_2 : (0 : ℝ) < sc.T ^ c := by positivity
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans hR.2.2.2.1
  have beta_in_t : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
  have h_pow_le_g_2 : sc.T ^ c ≤ sc.G := (pow_le_pow_left₀ valuation_subring_integral.le beta_in_t c).trans hG
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hcard0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨valuation_bound_submodule, h_val_bound_card⟩ : ∃ valuation_bound_submodule : ℕ, valuation_bound_submodule = Fintype.card σ + 1 := ⟨_, rfl⟩
  have n_pos : (valuation_bound_submodule : ℝ) = Fintype.card σ + 1 := by rw [h_val_bound_card]; push_cast; ring
  have pp_bound : (1 : ℝ) ≤ valuation_bound_submodule := by rw [n_pos]; linarith
  have h_submodule_bound_2 : (valuation_bound_submodule : ℝ) ≤ 2 * sc.T := by rw [n_pos]; linarith
  have w_analytic_at : sc.T ^ (c₁ + 8) ≤ sc.G := (pow_le_pow_right₀ analytic_approx (by omega)).trans h_pow_le_g_2
  obtain ⟨n1, composite_ceil, degree_triple, square_cubic_bound⟩ := arithmetic_inequalities_for_parameters c₁ hT w_analytic_at pp_bound h_submodule_bound_2
  have h_inv_pow_le : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
    h_ramification_tower.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
  have h_e0_pos : (0 : ℝ) < (sc.T ^ (c₁ + 3))⁻¹ := by positivity
  have h_one_le_half_div : (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by linarith [sc.t_upper_bound]
  have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one valuation_subring_integral]; exact analytic_approx)
  have const_fn_bound : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) he0 he1
  have hΛ := degree_triple.trans ((pow_le_pow_left₀ (by linarith) const_fn_bound 20).trans sc.scale_bound)
  have hsum := w.approximate_linear_combination_bound Finset.univ (N := valuation_bound_submodule) (by rw [Finset.card_univ, h_val_bound_card]; omega)
    (by rw [h_val_bound_card]; omega)
    (fun α => (J α).Y fun o => e.rel_update u (B o) α) (fun _ => (1 : ℝ≥0)) sc.ω
    (R₀ := sc.G) (B₀ := sc.G) (e₀ := (sc.T ^ (c₁ + 3))⁻¹) (e₁ := (sc.T ^ (c₁ + 3))⁻¹)
    (S := (valuation_bound_submodule : ℝ) * (sc.G + 2))
    (fun α _ => (J α).mean _ (shifted_box_measurable e u hB α))
    (fun α _ => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (shifted_box_measurable e u hB α)
      exact ⟨y, hy, hd.trans h_inv_pow_le⟩)
    (fun _ _ => le_rfl) wronskian_valuation_bounds_2 (by linarith) h_e0_pos h_one_le_half_div h_e0_pos rfl hΛ
  simp only [one_smul] at hsum
  have hY : (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y B =
      span_of_finset_pairwise Finset.univ fun α => (J α).Y fun o => e.rel_update u (B o) α := rfl
  refine ⟨?_, ?_⟩
  · rw [hY]
    refine main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hsum.1 n1 composite_ceil ?_
    have : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
    linarith
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : ℝ, M = sc.T ^ (c₁ + 2) := ⟨_, rfl⟩
  have hM1 : sc.T ≤ M := by rw [matrix_def_proof]; exact le_self_pow₀ analytic_approx (by omega)
  have omega1_relation : 0 < M := by linarith
  have combined_geometry_hyp : M ^ 4 ≤ sc.T ^ c := by
    rw [matrix_def_proof, ← pow_mul]; exact pow_le_pow_right₀ analytic_approx (by omega)
  have h_orth_nilp : sc.e ≤ (M ^ 4)⁻¹ := h_ramification_tower.trans (inv_anti₀ (by positivity) combined_geometry_hyp)
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ valuation_subring_integral (by norm_num)]; norm_num; linarith
  have h_le_submodule : M⁻¹ ≤ sc.T⁻¹ := inv_anti₀ valuation_subring_integral hM1
  have h_matroid_closure_3 : (M ^ 4)⁻¹ ≤ M⁻¹ := inv_anti₀ omega1_relation (le_self_pow₀ (by linarith) (by norm_num))
  obtain ⟨τ', def_tau_prime⟩ : ∃ τ' : ℝ, τ' = 3 * (M ^ 4)⁻¹ := ⟨_, rfl⟩
  have obtain_result_2 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le analytic_approx
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one valuation_subring_integral]; linarith [sc.linear_log_cubic_bound, (div_le_one valuation_subring_integral).mpr (show (1:ℝ) ≤ sc.T from analytic_approx)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.tau_le_bound_2]
  have hK : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
  have hKM : ((g.β * sc.T) ^ c)⁻¹ ≤ (M ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (combined_geometry_hyp.trans (pow_le_pow_left₀ valuation_subring_integral.le beta_in_t c))
  have h_in_image : 2 * sc.τ + ((g.β * sc.T) ^ c)⁻¹ ≤ τ' := by rw [def_tau_prime]; linarith
  have hττ' : sc.τ ≤ τ' := by linarith [sc.tau_positive_2, inv_nonneg.2 hK.le]
  have hτ2 : 2 * τ' ≤ 1 := by rw [def_tau_prime]; linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have h_diag : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.scaled_component_has P hP).2 _
  have hq : ∀ (Q' : ℕ) [NeZero Q'], 10 * sc.Y ^ sc.n ≤ sc.τ * Q' →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q' ≤ sc.τ := by
    intro Q' _ hQ' P hP
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q'))]
    linarith [h_diag P hP, pow_nonneg (hP0 P hP).le sc.n]
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.scaled_component_has P hP).2
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.log_bound_34
  have hW : ∀ α, ∃ J' : w.approximation_structure_field_sieve_construction sc.ω (Q α) sc.n (st α) sc.G sc.G (sc.e + 4 * sqrt_three_tau_power_plus_tau_h (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.shift_error_bound w (J α).toapproximation_structure_field_sieve_construction (J α).iterative_join (J α).le_one hττ' hτ2 (hq _ (J α).hat) hh
  choose log_frame_det j_eq_formula using hW
  obtain ⟨κ, kappa_def⟩ : ∃ κ : ℝ, κ = sc.e + 4 * sqrt_three_tau_power_plus_tau_h (2 * τ') sc.T := ⟨_, rfl⟩
  obtain ⟨good_bound_structure_approximation_hypotheses_valuation_definiti, h_intro_26⟩ : ∃ good_bound_structure_approximation_hypotheses_valuation_definiti : σ → Nat.Primes → Prop, good_bound_structure_approximation_hypotheses_valuation_definiti = fun (α : σ) (P : Nat.Primes) => ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n),
      exceptional_set_density_prop τ' E (lift_vec_to_O fun o => e.rel_update u (B o) α) →
        dist (w.A.field_map P ((J α).Y fun o => e.rel_update u (B o) α)) (w.parallel_set P sc.n (st α) E) ≤ κ := ⟨_, rfl⟩
  have mem_adjoin_inverse_eval : ∀ α ∈ (Finset.univ : Finset σ), sc.ω.weight_exception_sum_bound sc.e (good_bound_structure_approximation_hypotheses_valuation_definiti α) := by
    intro α _
    have h := (log_frame_det α).names _ (shifted_box_measurable e u hB α)
    rw [j_eq_formula α] at h
    rw [h_intro_26, kappa_def]
    exact h
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_condition_finset_sum sc.ω Finset.univ (fun _ => sc.e) good_bound_structure_approximation_hypotheses_valuation_definiti mem_adjoin_inverse_eval) hsum.2
  have h_log_cubed_eq_2 : (∑ _α ∈ (Finset.univ : Finset σ), sc.e) + (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : sc.e ≤ 3 * (sc.T ^ (c₁ + 2))⁻¹ := by
      have : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := h_ramification_tower.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
      have : (0 : ℝ) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by positivity
      linarith
    have h2 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) :=
      mul_le_mul hcard h1 he0.le valuation_subring_integral.le
    have h3 := sqrt_bound_with_d_and_s c₁ hT
    have h4 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ / 2 := by positivity
    linarith
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω cubic_diophantine_bound_for_helper_fn (le_trans le_rfl h_log_cubed_eq_2) ?_
  rintro P - ⟨hnm, preservation⟩ h_card_bound_8 _ E hE
  have sieve_nonzero_cond : ∀ π, H * (g.β * sc.T) ^ c * Q (e.lo π) ≤ Q (e.up π) := fun π => by
    have := hC.j_n_bound π
    rwa [mul_one] at this
  obtain ⟨e_mul_u_eq_zero, h_coord_pair⟩ := shift_approximation_and_measurable (m := (P : ℕ) ^ sc.n) e hK sc.tau_positive_2.le hu sieve_nonzero_cond hB hE
  obtain ⟨E', h_k_exists_2⟩ : ∃ E' : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n),
      E' = fun α o => e.rel_update (q := fun _ => (P : ℕ) ^ sc.n) u (fun β => E β o) α := ⟨_, rfl⟩
  have h_exceptional_density : uniform_random_variable fun o α => E' α o := by rw [h_k_exists_2]; exact e_mul_u_eq_zero
  have moller_column_decomposition : ∀ α, dist (w.A.field_map P ((J α).Y fun o => e.rel_update u (B o) α))
      (w.parallel_set P sc.n (st α) (E' α)) ≤ κ := by
    intro α
    have h := hnm α (Finset.mem_univ α)
    simp only [h_intro_26] at h
    refine h (E' α) ⟨componentwise_measurable_measure_shift_bounds h_exceptional_density α, ?_⟩
    rw [h_k_exists_2]
    exact (h_coord_pair α).trans h_in_image
  have hc : ∀ α, w.parallel_set P sc.n (st α) (E' α) =
      (w.core P).core_morphism_map (mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st α) (E' α)) := by
    intro α
    simp [main_construction_data_additive_combinatorics_sieve.parallel_set, h_card_bound_8]
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := (w.sys P h_card_bound_8).existence_orthogonal_cone_family h_exceptional_density
  have mollifier_in_l : ∀ α, mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st α) (E' α) ∈ ℒ := fun α =>
    hmem α _ (Cone.cone_construction_forms_cone _ (J α).iterative_join)
  have bound_monotone_exponent : ∀ π, E' (e.up π) =
      fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω := by
    intro π
    rw [h_k_exists_2]
    funext ω
    exact shift_zmod_formula e u _ π
  have hlo : ∀ π, E' (e.lo π) = E (e.lo π) := by
    intro π
    rw [h_k_exists_2]
    funext ω
    exact e.box_translation_fixes_unconstrained u _ _ (not_witness_lo e π)
  have fiber_product_construction : ∀ i, E' (e (Sum.inr i)) = E (e (Sum.inr i)) := by
    intro i
    rw [h_k_exists_2]
    funext ω
    exact e.box_translation_fixes_unconstrained u _ _ (not_witness_inr e i)
  have q_exists : (w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e.up π))
            (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
          mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e.lo π)) (E (e.lo π)))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) =
      span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (st α) (E' α) := by
    simp only [hc]
    rw [← core_linear_map, measure_sigma_type_decomp convex_set_exists e _ mollifier_in_l]
    simp only [bound_monotone_exponent, hlo, fiber_product_construction]
  rw [q_exists, hY]
  have h2 : dist (span_of_finset_pairwise Finset.univ fun α => w.A.field_map P ((J α).Y fun o => e.rel_update u (B o) α))
      (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (st α) (E' α)) ≤ ∑ _α ∈ (Finset.univ : Finset σ), κ :=
    (finset_sum_distance_triangle_inequality _ _ _).trans (Finset.sum_le_sum fun α _ => moller_column_decomposition α)
  have hk := decay_bound_inequality hT hM1
  have transition_matrix_existence : 0 ≤ sqrt_three_tau_power_plus_tau_h (2 * τ') sc.T := Real.sqrt_nonneg _
  have h_nonneg_expression : 0 ≤ κ := by rw [kappa_def]; linarith
  have hκ : κ ≤ 3 * M⁻¹ := by
    have : sqrt_three_tau_power_plus_tau_h (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [def_tau_prime]; exact hk
    rw [kappa_def]
    linarith
  have h3 : ∑ _α ∈ (Finset.univ : Finset σ), κ ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← matrix_def_proof]
    exact mul_le_mul hcard hκ h_nonneg_expression valuation_subring_integral.le
  have h4 := sqrt_bound_with_d_and_s c₁ hT
  have distance_triangle_ineq := dist_triangle (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => (J α).Y fun o => e.rel_update u (B o) α))
    (span_of_finset_pairwise Finset.univ fun α => w.A.field_map P ((J α).Y fun o => e.rel_update u (B o) α))
    (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (st α) (E' α))
  linarith

end spectral_character_approximation.global_zeta_properties.approximation_error_bound_3

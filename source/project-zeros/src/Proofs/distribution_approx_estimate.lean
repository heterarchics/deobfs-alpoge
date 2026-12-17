module

public import Proofs.fiberwise_module_lift
public import Proofs.galois_field_decomposition
public import Proofs.zmod_coprime_injectivity
public import Proofs.decomposition_approximation
public import Proofs.binary_op_additivity
public import Proofs.energy_residual_bounds
public import Proofs.symmetric_approximation_bound
public import Proofs.diophantine_approximation_bounds_3
public import Proofs.eigenvalue_count_regulator_bounds
public import Proofs.independent_family_isomorphism
public import Proofs.convex_set_binary_op
public import Proofs.kernel_equivariance_local
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.outer_measure_properties
public import Proofs.quotient_seminorm_projection
public import Proofs.reduction_map_monotonicity

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.distribution_approximation_estimates

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem split (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ infinite_place_coefficient_data k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ f : κ → main_structure_spectral_character_approximation.quotient_valid_sections L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → block_diagonal_matrix_house_bound_infrastructure k = block_diagonal_matrix_house_bound_infrastructure k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.fiber_sum (main_structure_spectral_character_approximation.fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.good_norm_condition m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      inner_product_form (E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) (E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure N X full_theorem_hypotheses_bundle) ≤ E.entropy_bound_diophantine_approximation_main_10 κ q + (E.Z ^ k)⁻¹ := by
  intro infinite_place_coefficient_data k
  obtain ⟨k', c₁, h₁⟩ := main_structure_spectral_character_approximation.main_approximation_theorem_diophantine_approximation_main_10 (L := L) infinite_place_coefficient_data k
  obtain ⟨c₂, h₂⟩ := main_structure_spectral_character_approximation.diophantine_approximation_existence_diophantine_approximation_main_10 hH k'
  obtain ⟨c₃, h₃⟩ := main_structure_spectral_character_approximation.convex_combination_bound_diophantine_approximation_main_10 (L := L) infinite_place_coefficient_data
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF f hf hd r N ht hr hS hq hN
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hU := (spectral_character_approximation.approximation_decomposition_bounds.sum_elim_family_construction E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF).1
  obtain ⟨hm1, witt_map_eq, -, h_bound_116, -, -, h_eighth_comp, -, h_tau_result, -, -, -⟩ := hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast witt_map_eq.trans E.z_le_sc_n
  have coordinate_satisfies_H : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have valuation_bound_submodule_2 : N ≠ 0 := by
    rintro rfl
    exact NeZero.ne q' (by rw [hq, zero_mul])
  haveI : NeZero N := ⟨valuation_bound_submodule_2⟩
  set T : product_finite_type → ι → vec_mod_q E.w.D q' := fun o b => full_theorem_hypotheses_bundle b o with ht_def
  set T' : product_finite_type → κ → vec_mod_q E.w.D q := fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o with h_t_prime_def
  set V : product_finite_type → ι → vec_mod_q E.w.D N := fun o b => basis_repr_to_zmod (E.w.basis_poly_term 1) N (E.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o) with h_eval_2
  have hUp : uniform_random_variable (shifted_pair T T') := hU
  have hUT : uniform_random_variable T := uniform_random_variable.fst_2 hUp
  have hUT' : uniform_random_variable T' := uniform_random_variable.snd hUp
  have b_in_k0 : ∀ b, uniform_random_variable (full_theorem_hypotheses_bundle b) := fun b => uniform_random_variable.stab_one hUT b
  have surj_lift_composite := zmod_coprime_injectivity.surjective_lift_composite E full_theorem_hypotheses_bundle hUT r N hq hN
  have hUV : uniform_random_variable V := uniform_random_variable.snd surj_lift_composite
  have mem_v : measurable_wrt V T := by
    intro ω ω' h
    funext b
    have hb : full_theorem_hypotheses_bundle b ω = full_theorem_hypotheses_bundle b ω' := congrFun h b
    simp only [h_eval_2]
    change basis_repr_to_zmod (E.w.basis_poly_term 1) N (lift_vec_to_O (E.w.basis_poly_term 1) (full_theorem_hypotheses_bundle b ω)) = basis_repr_to_zmod (E.w.basis_poly_term 1) N (lift_vec_to_O (E.w.basis_poly_term 1) (full_theorem_hypotheses_bundle b ω'))
    rw [hb]
  set G : ι → main_structure_spectral_character_approximation.quotient_valid_sections L := fun b => main_structure_spectral_character_approximation.fiberwise_sum block_diagonal_matrix_house_bound_infrastructure f b with h_zero_2
  have hG : ∀ b τ j, G b τ j ≤ m := by
    intro b τ j
    show ∑ k ∈ Finset.univ.filter (fun k => block_diagonal_matrix_house_bound_infrastructure k = b), f k τ j ≤ m
    by_cases h0 : ∃ k₀ ∈ Finset.univ.filter (fun k => block_diagonal_matrix_house_bound_infrastructure k = b), f k₀ τ j ≠ 0
    · obtain ⟨k₀, hk₀, kernel_nonzero_2⟩ := h0
      rw [Finset.sum_eq_single_of_mem k₀ hk₀ fun k hk degree_le_x => ?_]
      · exact hf k₀ τ j
      · have e1 := (Finset.mem_filter.1 hk).2
        have e2 := (Finset.mem_filter.1 hk₀).2
        exact hd k₀ k (Ne.symm degree_le_x) (e2.trans e1.symm) τ j kernel_nonzero_2
    · push_neg at h0
      rw [Finset.sum_eq_zero h0]
      exact Nat.zero_le _
  have unit_factorization_2 : ∀ b, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (G b)) q' := fun b => E.bounded_multiplicity_implies_counting (G b) (hG b) hm1 hmn witt_map_eq h_tau_result
  have h_main_2 : ∀ b, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (E.mk_word (G b)) :=
    fun b => ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (unit_factorization_2 b).2.2.2.1⟩
  have smear_eq_sum_elim : ∀ b, E.weighted_step_function (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) = E.mk_word (G b) := by
    intro b
    funext τ k μ
    simp only [main_structure_spectral_character_approximation.weighted_step_function, main_structure_spectral_character_approximation.mk_word]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have val_approximation : ∀ b, E.closeness_condition m r (E.Z ^ k')⁻¹ (E.mk_word (G b)) := by
    intro b
    have h := h₂ E h_prob_indep_bound_5 m r (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) (G b) hm1 witt_map_eq hmn hr (hG b)
      (by rw [smear_eq_sum_elim]; exact (unit_factorization_2 b).2.2.2.1) (by rw [smear_eq_sum_elim]; intro _ _ _; exact le_rfl) (ht b)
    rwa [smear_eq_sum_elim] at h
  have h_gal_fixes_ratio : ∀ b, stabilizer_of_coloring T (E.ℛ.sieve_map_definition (E.mk_word (G b)) q' (full_theorem_hypotheses_bundle b)) := by
    intro b g hg
    refine E.ℛ.fix (full_theorem_hypotheses_bundle b) (h_main_2 b) h_tau_result (b_in_k0 b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have stabilizer_fixes : stabilizer_of_coloring T (E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle) := (fixed_set_of_cocycle_nonempty_closed T).1.span_of_finset_pairwise fun b _ => h_gal_fixes_ratio b
  have pow_le_house_pow := additive_combinatorics_sieve.Field.Ext.norm_add_nonneg_smul E.w.toExt
  have h_cone_prob_indep : convex_cone_with_addition {x : E.w.W.M.F | is_nonpositive_on_special_set x} := ⟨by
      have h0 := loc_implies_of_construction (W := E.w.W) (Loc.pair_relation_base hUT'.1 (Z' := fun _ : product_finite_type => ()) (fun _ _ _ => rfl))
      rwa [W_const_eq_zero] at h0, fun c x hx => pow_le_house_pow.2.2 c x hx, fun x hx y hy => pow_le_house_pow.2.1 x y hx hy⟩
  have h_13 : is_nonpositive_on_special_set (E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle) :=
    h_cone_prob_indep.span_of_finset_pairwise fun b _ => E.ℛ.apply_satisfies (full_theorem_hypotheses_bundle b) (h_main_2 b) h_tau_result (b_in_k0 b)
  have h_analytic_4 : stabilizer_of_coloring T' (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := W_Z_satisfies_predicate hUT'.1
  have hAN : is_nonpositive_on_special_set (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := loc_implies_of_construction hUT'.1
  have h_fixing_subgroup_fixes : stabilizer_of_coloring T (kernel_quotient_path_construction E.w.W V) := stabilizer_of_coloring.mono (W_Z_satisfies_predicate hUV.1) mem_v
  have h_disj_property : is_nonpositive_on_special_set (kernel_quotient_path_construction E.w.W V) := loc_implies_of_construction hUV.1
  have h_ae_linear : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep V T' := (uniform_random_variable.indep_2 hUp).mono mem_v (fun _ _ h => h)
  have h_rank_function : E.combined_mf_with_pair block_diagonal_matrix_house_bound_infrastructure N X full_theorem_hypotheses_bundle = kernel_quotient_path_construction E.w.W V ⊞₂ E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle := (indep_pair_map_add_and_orthogonal (W := E.w.W) h_ae_linear).1
  have hsplit := spectral_character_approximation.approximation_decomposition_bounds.binary_op_additivity E.w hUp stabilizer_fixes h_fixing_subgroup_fixes h_analytic_4 h_analytic_4 h_13 h_disj_property hAN hAN
  have hnA : inner_product_form (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) = E.entropy_bound_diophantine_approximation_main_10 κ q := by
    rw [norm_sq_eq_sq_norm, show E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle = kernel_quotient_path_construction E.w.W T' from rfl, main_structure_spectral_character_approximation.residual_squared_equals_log_card E T' hUT',
      main_structure_spectral_character_approximation.entropy_bound_diophantine_approximation_main_10, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have log_measure_bound : Real.log (Fintype.card (ι → vec_mod_q E.w.D N)) ≤ E.Z ^ infinite_place_coefficient_data := by
    refine le_trans ?_ h_eighth_comp
    rw [main_structure_spectral_character_approximation.entropy_bound_diophantine_approximation_main_10, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow, ← mul_assoc]
    have h_log_le_transfer : (N : ℝ) ≤ q' := by
      rw [hq]
      exact_mod_cast Nat.le_mul_of_pos_right N (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.P)) r)
    have hN1 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero valuation_bound_submodule_2
    gcongr
  have h_support_subset_5 : norm_from_origin (kernel_quotient_path_construction E.w.W V) ≤ E.Z ^ infinite_place_coefficient_data := by
    have h2 := main_structure_spectral_character_approximation.residual_squared_equals_log_card E V hUV
    have hp : (1 : ℝ) ≤ E.Z ^ infinite_place_coefficient_data := one_le_pow₀ coordinate_satisfies_H
    have h0 := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction E.w.W V)
    nlinarith
  have h_t_apply : E.stewart_theorem_identity (kernel_quotient_path_construction E.w.W V) := by
    have h := h₃ E w_unipotent (ν := Empty) (μ := Unit) m (fun _ => 0) (fun _ => 1) (fun _ _ => 0)
      (fun _ => ι → vec_mod_q E.w.D N) (fun _ => V) (fun _ => 0) (fun _ => 1)
      (by simp only [Fintype.card_empty, Nat.cast_zero]; positivity)
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ coordinate_satisfies_H)
      (fun e => e.elim) (fun e => e.elim) (fun _ => hUV) (fun _ => log_measure_bound) (fun e => e.elim) (fun _ => le_rfl)
    simpa [Finset.univ_eq_empty, Finset.univ_unique] using h
  have disc_bound_implies_b := h₁ E h_approx_condition (ν := ι) m r (fun b => E.mk_word (G b)) (fun _ => q') full_theorem_hypotheses_bundle (fun b => E.lift_to_power r (full_theorem_hypotheses_bundle b)) V
    (kernel_quotient_path_construction E.w.W V) h_bound_116 witt_map_eq hr unit_factorization_2 val_approximation (fun _ => hS) hUT surj_lift_composite
    (fun b => by rw [sieve_projection_bounds.prob_of_false (fun o h => h rfl)]; linarith [E.sc.tau_positive_2]) h_t_apply h_support_subset_5
    (W_Z_satisfies_predicate hUV.1)
  have h_main_bound_3 := E.S.res.integral_monotone_in_distance (E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle) (kernel_quotient_path_construction E.w.W V)
  rw [h_rank_function, hsplit.2, hnA]
  have : inner_product_form (E.lifted_module_construction block_diagonal_matrix_house_bound_infrastructure f q' full_theorem_hypotheses_bundle) (kernel_quotient_path_construction E.w.W V) ≤ (E.Z ^ k)⁻¹ := h_main_bound_3.trans disc_bound_implies_b
  linarith

end spectral_character_approximation.distribution_approximation_estimates

end

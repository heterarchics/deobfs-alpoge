module
public import Proofs.combined_shifted_map_entropy
public import Proofs.galois_field_decomposition
public import Proofs.binary_op_additivity
public import Proofs.decomposition_approximation
public import Proofs.pairwise_height_lower_bound
public import Proofs.field_independence_counting
public import Proofs.zmod_lift_independence

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.approximation_decomposition_bounds.valuation_difference_bounds.uniform_exponent_and_approximation_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lower_bound_weighted_sum : ∀ infinite_place_coefficient_data : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ (Θ : ι → bounded_measurable_function L) (s : ℝ), (∀ b, bounded_measurable_function.is_pull_family E.g m (Θ b)) → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : bounded_measurable_function L) (k₁ : κ), E.parameter_size_constraints_complexity_degree_bounds m a q →
      -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form (E.ℛ.sieve_map_definition a q (X k₁)) (span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ block_diagonal_matrix_house_bound_infrastructure k₁) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) ⊞₂
          (s / E.A).toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := by
  intro infinite_place_coefficient_data
  refine ⟨infinite_place_coefficient_data + 1, ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF Θ s h_main_implication_2 hsA _ a k₁ h_good_regime
  classical
  haveI := E.w.is_dense_field_ext
  obtain ⟨hU, h_sum_elim_eq⟩ := sum_elim_family_construction E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF
  obtain ⟨_, _, h_obtained_3, _, _, h_last_condition, _, h_a_le_bound, h_witt_cong, _, _, _⟩ := hF
  set k := block_diagonal_matrix_house_bound_infrastructure k₁ with hk
  let Ab : product_finite_type → (κ → vec_mod_q E.w.D q) := fun o j => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle j o
  let T : product_finite_type → vec_mod_q E.w.D q' × (κ → vec_mod_q E.w.D q) := fun o => (full_theorem_hypotheses_bundle k o, Ab o)
  let T' : product_finite_type → ({b // b ≠ k} → vec_mod_q E.w.D q') := fun o b => full_theorem_hypotheses_bundle b.1 o
  let e₁ : (ι → vec_mod_q E.w.D q') × (κ → vec_mod_q E.w.D q) ≃
      (vec_mod_q E.w.D q' × ({b // b ≠ k} → vec_mod_q E.w.D q')) × (κ → vec_mod_q E.w.D q) :=
    Equiv.prodCongr (Equiv.piSplitAt k (fun _ => vec_mod_q E.w.D q')) (Equiv.refl _)
  let e₂ : (vec_mod_q E.w.D q' × ({b // b ≠ k} → vec_mod_q E.w.D q')) × (κ → vec_mod_q E.w.D q) ≃
      (vec_mod_q E.w.D q' × (κ → vec_mod_q E.w.D q)) × ({b // b ≠ k} → vec_mod_q E.w.D q') :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc _ _ _).symm)
  have h_indep_family_2 : uniform_random_variable (shifted_pair T T') := by
    have h := independent_family_measure.indep_equiv_map hU (e₁.trans e₂)
    convert h using 1
    funext o
    rfl
  have hUX : uniform_random_variable (fun o k' => X k' o) := independent_family_measure.indep_fst (E' := fun o b => full_theorem_hypotheses_bundle b o) h_obtained_3
  have h_proper_analytic_19 : uniform_random_variable (fun o b => full_theorem_hypotheses_bundle b o) := independent_family_measure.pair_independent_snd (E := fun o k' => X k' o) h_obtained_3
  have h_upper_bound_7 : uniform_random_variable (X k₁) := ((indep_pi_iff (E := fun k' => X k')).1 hUX).1 k₁
  have b_in_k0 : ∀ b, uniform_random_variable (full_theorem_hypotheses_bundle b) := ((indep_pi_iff (E := fun b => full_theorem_hypotheses_bundle b)).1 h_proper_analytic_19).1
  have indep_family_2 : Loc Ab := (independent_family_measure.pair_independent_snd (E := fun o b => full_theorem_hypotheses_bundle b o) hU).1
  have last_component_8 : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨h_good_regime.1, h_good_regime.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_good_regime.2.2.2.1⟩
  have exp_lower_bound : ∀ b, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (Θ b) := fun b =>
    ⟨h_good_regime.1, h_good_regime.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_main_implication_2 b⟩
  set x := E.ℛ.sieve_map_definition a q (X k₁) with hx
  set t : ℝ≥0 := (s / E.A).toNNReal with ht
  set x' := t • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle with hx'
  set u' := span_of_finset_pairwise (Finset.univ.filter fun b => b ≠ k) (fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) with hu'
  have h_norm_le_t : measurable_wrt (X k₁) T := by
    intro ω ω' h
    apply (h_sum_elim_eq k₁).1 ω ω'
    have h1 : full_theorem_hypotheses_bundle k ω = full_theorem_hypotheses_bundle k ω' := congrArg Prod.fst h
    have h2 : Ab ω = Ab ω' := congrArg Prod.snd h
    exact Prod.ext h1 (congrFun h2 k₁)
  have h_transpose_eq : measurable_wrt Ab T := fun ω ω' h => congrArg Prod.snd h
  have hxF : stabilizer_of_coloring T x := (E.ℛ.fix (X k₁) last_component_8 h_a_le_bound h_upper_bound_7).mono h_norm_le_t
  have h_alpha_coord_eq : is_nonpositive_on_special_set x := E.ℛ.apply_satisfies (X k₁) last_component_8 h_a_le_bound h_upper_bound_7
  have h_analytic_4 : E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle = kernel_quotient_path_construction E.w.W Ab := rfl
  have x_prime_expansion : stabilizer_of_coloring T x' := by
    have h0 : stabilizer_of_coloring T (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := by rw [h_analytic_4]; exact (W_Z_satisfies_predicate indep_family_2).mono h_transpose_eq
    intro g hg
    rw [hx', smul_comm, h0 g hg]
  have h_nonpositive_9 : is_nonpositive_on_special_set x' := by rw [hx', h_analytic_4]; exact (loc_implies_of_construction indep_family_2).smul t
  have h_fourth_component_13 : stabilizer_of_coloring T' u' := by
    refine additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting.measurable_product_map E.w _ fun b hb => ?_
    refine (E.ℛ.fix (full_theorem_hypotheses_bundle b) (exp_lower_bound b) h_witt_cong (b_in_k0 b)).mono ?_
    intro ω ω' h
    exact congrFun h ⟨b, (Finset.mem_filter.1 hb).2⟩
  have derivation_const : is_nonpositive_on_special_set u' :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting.independent_sum_preserves_condition E.w _ fun b _ => E.ℛ.apply_satisfies (full_theorem_hypotheses_bundle b) (exp_lower_bound b) h_witt_cong (b_in_k0 b)
  have comap_pullback_fst : stabilizer_of_coloring T' (0 : E.w.W.M.F) := by
    have h := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independence_counting.measurable_product_map (Z := T') E.w (∅ : Finset ι)
      (u := fun b => E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) (fun b hb => absurd hb (Finset.notMem_empty b))
    simpa [span_of_finset_pairwise] using h
  have h_radius_ineq : is_nonpositive_on_special_set (0 : E.w.W.M.F) := entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.zero_is_in_cone
  have hsplit := (binary_op_additivity E.w h_indep_family_2 hxF x_prime_expansion comap_pullback_fst h_fourth_component_13 h_alpha_coord_eq h_nonpositive_9 h_radius_ineq derivation_const).2
  rw [entropy_decomposition_determinant.normed_smul_metric_space.op_zero_right, entropy_decomposition_determinant.normed_smul_metric_space.zero_cone_shift_subtraction_properties, add_zero] at hsplit
  have hgoal : inner_product_form x (u' ⊞₂ x') = ↑t * inner_product_form x (kernel_quotient_path_construction E.w.W Ab) := by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.op_commutativity, hsplit, hx', h_analytic_4, entropy_decomposition_determinant.normed_smul_metric_space.inner_smul_right_normed_cone_structure]
  rw [hgoal]
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_log_height_bound_2 : H Ab ≤ E.sc.T ^ 2 := by
    have h1 : H Ab ≤ Real.log (Fintype.card (κ → vec_mod_q E.w.D q)) := additive_combinatorics_sieve.entropy_upper_bound_log_card indep_family_2
    have h2 : Real.log (Fintype.card (κ → vec_mod_q E.w.D q)) = E.entropy_bound_diophantine_approximation_main_10 κ q := by
      simp only [main_structure_spectral_character_approximation.entropy_bound_diophantine_approximation_main_10, vec_mod_q, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    have h3 : E.Z ^ infinite_place_coefficient_data ≤ E.sc.T :=
      (pow_le_pow_right₀ jac_det_field (Nat.le_succ infinite_place_coefficient_data)).trans hE.2.1
    have h4 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    linarith
  have hN := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.height_and_inner_product_lower_bounds.lower_bound_y_x_z E.ℛ hc1 last_component_8 h_a_le_bound h_upper_bound_7 indep_family_2 h_log_height_bound_2
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
  have height_eq_one_when_in_ring : (t : ℝ) ≤ 1 := by
    rw [ht, Real.coe_toNNReal']
    exact max_le (div_le_one_of_le₀ hsA (NNReal.coe_nonneg _)) zero_le_one
  have h_ramification_tower : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.chain_edge_lengths_positive.le (sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left hN height_of_finite_family_nonneg
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right height_eq_one_when_in_ring h_ramification_tower
  nlinarith

end spectral_character_approximation.approximation_decomposition_bounds.valuation_difference_bounds.uniform_exponent_and_approximation_bounds

end

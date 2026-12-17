module
public import Proofs.conditional_expectation_tail
public import Proofs.relation_type_transfer
public import Proofs.frame_coefficient_transfer
public import Proofs.filtration_error_terms
public import Proofs.lattice_weight_antitone
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.extension_existence_and_fiber_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters independent_family_measure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L}

section h_section_15

variable {S : parameter_structure_modular_frame_parameters} {D : Type} [Fintype D] [DecidableEq D]

theorem initial_step_property (X : local_data_modular_frame_parameters S D) : measurable_wrt (X.X 0) (shifted_pair X.select_vector X.V) := by
  intro ω ω' h
  simp only [shifted_pair, Prod.mk.injEq] at h
  funext c
  simp [local_data_modular_frame_parameters.X, local_data_modular_frame_parameters.local_coefficient, local_data_modular_frame_parameters.T, h.1, h.2]

theorem equal_params_imply_equal_T (X : local_data_modular_frame_parameters S D) {ω ω' : product_finite_type} (h_subset_orbit : X.select_vector ω = X.select_vector ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω' ∧ X.local_coefficient j ω = X.local_coefficient j ω' := by
  have h_mem_zero_locus : ∀ j, X.local_coefficient j ω = X.local_coefficient j ω' := by
    intro j
    funext c
    simp only [local_data_modular_frame_parameters.local_coefficient, hV, hA]
  intro j
  refine ⟨?_, h_mem_zero_locus j⟩
  induction j with
  | zero =>
    funext c
    simp only [local_data_modular_frame_parameters.T, h_subset_orbit]
  | succ j ih =>
    funext c
    simp only [local_data_modular_frame_parameters.T, ih, h_mem_zero_locus j]

theorem equal_params_imply_equal_Xprime (X : local_data_modular_frame_parameters S D) {ω ω' : product_finite_type} (h_subset_orbit : X.select_vector ω = X.select_vector ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  obtain ⟨valuation_subring_integral, ha0⟩ := equal_params_imply_equal_T X h_subset_orbit hV hA j
  obtain ⟨analytic_approx, imaginary_part_inequality⟩ := equal_params_imply_equal_T X h_subset_orbit hV hA (j + 1)
  funext c
  simp only [local_data_modular_frame_parameters.X', local_data_modular_frame_parameters.X, valuation_subring_integral, ha0, analytic_approx, imaginary_part_inequality]

end h_section_15

theorem reduced_matrix_construction (hH : field_galois_approximation.uniform_nonempty_property L) : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    ∀ j < F.S.r, approximable_by_cones E.w.toExt {conditional_expectation_term F j} {F.B, wt F j} := by
  refine ⟨0, fun E _ F j hj => ?_⟩
  let ring_int_embedding : Fin F.S.r := ⟨j, hj⟩
  let T : product_finite_type → vec_mod_q E.w.D F.S.frame_determinant_bounded := fun ω => F.X.U ω ring_int_embedding
  let T' : product_finite_type → vec_mod_q E.w.D F.S.Ω × vec_mod_q E.w.D F.S.max_power_def × ((i : Fin F.S.r) → vec_mod_q E.w.D (F.S.N ((i : ℕ) + 1))) ×
      ({i : Fin F.S.r // i ≠ ring_int_embedding} → vec_mod_q E.w.D F.S.frame_determinant_bounded) :=
    fun ω => (F.X.select_vector ω, F.X.V ω, F.X.A ω, fun i => F.X.U ω i)
  let e0 := Equiv.piSplitAt ring_int_embedding (fun _ : Fin F.S.r => vec_mod_q E.w.D F.S.frame_determinant_bounded)
  let e : (vec_mod_q E.w.D F.S.Ω × vec_mod_q E.w.D F.S.max_power_def × ((i : Fin F.S.r) → vec_mod_q E.w.D (F.S.N ((i : ℕ) + 1))) ×
      (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded)) ≃ (vec_mod_q E.w.D F.S.frame_determinant_bounded × (vec_mod_q E.w.D F.S.Ω × vec_mod_q E.w.D F.S.max_power_def ×
      ((i : Fin F.S.r) → vec_mod_q E.w.D (F.S.N ((i : ℕ) + 1))) × ({i : Fin F.S.r // i ≠ ring_int_embedding} → vec_mod_q E.w.D F.S.frame_determinant_bounded))) :=
    { toFun := fun p => ((e0 p.2.2.2).1, (p.1, p.2.1, p.2.2.1, (e0 p.2.2.2).2))
      invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, e0.symm (p.1, p.2.2.2.2))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hP : uniform_random_variable (shifted_pair T T') := independent_family_measure.indep_equiv_map F.X.unit_interval_measure e
  obtain ⟨-, hT', -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hP
  have hU : uniform_random_variable F.X.U := by
    obtain ⟨-, h_indep_bound_3, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (F.X.unit_interval_measure : uniform_random_variable (shifted_pair F.X.select_vector (shifted_pair F.X.V (shifted_pair F.X.A F.X.U))))
    obtain ⟨-, hAU, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_indep_bound_3
    exact (indep_pair_iff_probabilistic_independence_bounds_3.1 hAU).2.1
  have h_upper_bound_7 : ∀ k (hk : k < F.S.r), uniform_random_variable fun ω => F.X.U ω ⟨k, hk⟩ := fun k hk => (indep_pi_iff.1 hU).1 ⟨k, hk⟩
  have h_cong_lift : ∀ k, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e k) := fun k =>
    ⟨F.m_ge_one.trans F.m_leq_D_n, F.m_le_sc_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F k⟩
  have hcone := (fixed_set_of_cocycle_nonempty_closed (X := E.w.W.M.F) T').1
  have hoff : ∀ k, k ≠ j → stabilizer_of_coloring T' (conditional_expectation_term F k) := by
    intro k hkj
    by_cases hk : k < F.S.r
    · have h_sum_elim_eq : measurable_wrt (fun ω => F.X.U ω ⟨k, hk⟩) T' := by
        intro ω ω' h
        have kernel_nonzero_2 : (⟨k, hk⟩ : Fin F.S.r) ≠ ring_int_embedding := fun h' => hkj (congrArg Fin.val h')
        exact congrArg (fun p => p.2.2.2 ⟨⟨k, hk⟩, kernel_nonzero_2⟩) h
      rw [conditional_expectation_term, dif_pos hk]
      exact stabilizer_of_coloring.mono (E.ℛ.fix _ (h_cong_lift k) F.good_sequence_properties (h_upper_bound_7 k hk)) h_sum_elim_eq
    · rw [conditional_expectation_term, dif_neg hk]
      exact hcone.zero
  have hX' : ∀ i : ℕ, measurable_wrt (F.X.X' i) T' := by
    intro i ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact equal_params_imply_equal_Xprime F.X h.1 h.2.1 h.2.2.1 i
  have h_measure_bound_3 : stabilizer_of_coloring T' F.sigma_weighted_sum := by
    refine hcone.span_of_finset_pairwise fun i _ => hcone.smul _ _ ?_
    exact stabilizer_of_coloring.mono (W_Z_satisfies_predicate (hT'.1.pair_relation_base (hX' i))) (hX' i)
  have main_result_with_hypotheses_padic_matrix_lie_algebra : stabilizer_of_coloring T' (tail_sum_term F (j + 1)) := hcone.span_of_finset_pairwise fun i _ => hoff _ (by omega)
  have h_log_height_nonneg_4 : uniform_random_variable (F.X.X 0) := by
    have h0 := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
    have h1 := (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 h0).2.1).1
    exact (indep_pi_iff.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have chain_tails : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨F.existence_of_threshold_c_top.1, F.existence_of_threshold_c_top.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, F.existence_of_threshold_c_top.2.2.2.1⟩
  have hfB : measurable_wrt (F.X.X 0) T' := by
    intro ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact initial_step_property F.X ω ω' (by simp only [shifted_pair, Prod.mk.injEq]; exact ⟨h.1, h.2.1⟩)
  have hB : stabilizer_of_coloring T' F.B := stabilizer_of_coloring.mono (E.ℛ.fix (F.X.X 0) chain_tails F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4) hfB
  have hR : stabilizer_of_coloring T (conditional_expectation_term F j) := by
    rw [conditional_expectation_term, dif_pos hj]
    exact E.ℛ.fix _ (h_cong_lift j) F.good_sequence_properties (h_upper_bound_7 j hj)
  refine spectral_character_approximation.dense_embedding_data.relation_transfer_between_types hP ?_ ?_
  · intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact hR
  · intro z hz
    rcases hz with rfl | hz
    · exact hB
    · rw [Set.mem_singleton_iff.1 hz]
      exact hcone.box _ main_result_with_hypotheses_padic_matrix_lie_algebra _ (hcone.smul _ _ h_measure_bound_3)

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.extension_existence_and_fiber_construction

end

module
public import Proofs.combined_shifted_map_entropy
public import Proofs.galois_field_decomposition
public import Proofs.decomposition_approximation
public import Proofs.energy_residual_bounds
public import Proofs.independent_family_isomorphism
public import Proofs.convex_set_binary_op
public import Proofs.component_pairing_vanishing

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.weighted_sum_inequalities

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weighted_sum_identity_weighted_sum_inequalities_3 (E : main_structure_spectral_character_approximation L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q)
    (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q') (infinite_place_coefficient_data : ℕ) (hF : E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle) (Θ : ι → bounded_measurable_function L) (s : ℝ)
    (h_main_implication_2 : ∀ b, bounded_measurable_function.is_pull_family E.g m (Θ b)) (hs : 0 ≤ s) :
    inner_product_form (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) (E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle) = s * E.entropy_bound_diophantine_approximation_main_10 κ q := by
  have hU := (spectral_character_approximation.approximation_decomposition_bounds.sum_elim_family_construction E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF).1
  obtain ⟨hm1, witt_map_eq, -, -, -, -, -, -, h_tau_result, -, -, -⟩ := hF
  set T : product_finite_type → ι → vec_mod_q E.w.D q' := fun o b => full_theorem_hypotheses_bundle b o with ht_def
  set T' : product_finite_type → κ → vec_mod_q E.w.D q := fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o with h_t_prime_def
  have hUp : uniform_random_variable (shifted_pair T T') := hU
  have hUT : uniform_random_variable T := uniform_random_variable.fst_2 hUp
  have hUT' : uniform_random_variable T' := uniform_random_variable.snd hUp
  have b_in_k0 : ∀ b, uniform_random_variable (full_theorem_hypotheses_bundle b) := fun b => uniform_random_variable.stab_one hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast witt_map_eq.trans E.z_le_sc_n
  have h_main_2 : ∀ b, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_main_implication_2 b⟩
  have h_gal_fixes_ratio : ∀ b, stabilizer_of_coloring T (E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) := by
    intro b g hg
    refine E.ℛ.fix (full_theorem_hypotheses_bundle b) (h_main_2 b) h_tau_result (b_in_k0 b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have h_stabilizer_3 : stabilizer_of_coloring T (span_of_finset_pairwise Finset.univ fun b => E.A • E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) :=
    (fixed_set_of_cocycle_nonempty_closed T).1.span_of_finset_pairwise fun b _ => (fixed_set_of_cocycle_nonempty_closed T).1.smul _ _ (h_gal_fixes_ratio b)
  have hloc : Loc T' := hUT'.1
  have h_analytic_4 : stabilizer_of_coloring T' (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := W_Z_satisfies_predicate hloc
  have hN : is_nonpositive_on_special_set (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := loc_implies_of_construction hloc
  haveI := E.w.toExt.is_dense_field_ext
  have h0 : inner_product_form (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) (span_of_finset_pairwise Finset.univ fun b => E.A • E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) = 0 :=
    inner_indep_families_zero (uniform_random_variable.indep_2 hUp).symm hN h_analytic_4 h_stabilizer_3
  have hn : norm_from_origin (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) ^ 2 = E.entropy_bound_diophantine_approximation_main_10 κ q := by
    rw [show E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle = kernel_quotient_path_construction E.w.W T' from rfl, residual_squared_equals_log_card E T' hUT', entropy_bound_diophantine_approximation_main_10, Fintype.card_fun,
      Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have hu : E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle =
      s.toNNReal • E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle ⊞₂ span_of_finset_pairwise Finset.univ (fun b => E.A • E.ℛ.sieve_map_definition (Θ b) q' (full_theorem_hypotheses_bundle b)) := by
    rw [weighted_sum_mf, op_commutativity]
  rw [hu, entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution.inner_product_expansion_geodesic, h0, hn, Real.coe_toNNReal _ hs, add_zero]

theorem restrict_parameters_to_smaller_exponent (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ infinite_place_coefficient_data k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (block_diagonal_matrix_house_bound_infrastructure : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → product_finite_type → vec_mod_q E.w.D q) (full_theorem_hypotheses_bundle : ι → product_finite_type → vec_mod_q E.w.D q'),
      E.parameter_constraints_diophantine_approximation_main_10 infinite_place_coefficient_data block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle →
    ∀ (r : ℕ) (Θ : ι → bounded_measurable_function L) (s : ℝ), (∀ b, bounded_measurable_function.is_pull_family E.g m (Θ b)) → (∀ b, E.closeness_condition m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.good_norm_condition m r q → E.good_norm_condition m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → quotient_valid_sections L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → block_diagonal_matrix_house_bound_infrastructure k = block_diagonal_matrix_house_bound_infrastructure k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      s * E.entropy_bound_diophantine_approximation_main_10 κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) (E.S.base_point (E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle)) := by

  intro infinite_place_coefficient_data k
  refine ⟨0, 0, ?_⟩
  intro E hE ι κ _ _ _ _ block_diagonal_matrix_house_bound_infrastructure m q q' _ _ X full_theorem_hypotheses_bundle hF r Θ s h_main_implication_2 h_has_fderiv_2 hS hS' hr hΘ hsA hβ f hf hd
  have hb := (E.S.pair_equiv_fin_mul.inner_product_and_distance_inequality (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) (E.weighted_sum_mf block_diagonal_matrix_house_bound_infrastructure Θ s X full_theorem_hypotheses_bundle)).1
  have hloc : Loc (fun o k => E.combined_shifted_map block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle k o) :=
    (spectral_character_approximation.approximation_decomposition_bounds.sum_elim_family_construction E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF).1.1.comp Prod.snd
  have hN : is_nonpositive_on_special_set (E.combined_mf_from_families block_diagonal_matrix_house_bound_infrastructure X full_theorem_hypotheses_bundle) := loc_implies_of_construction hloc
  have hm := spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound.component_vanishing_pairing.component_vanishes_component_vanishing_pairing E.w.toExt hN
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  rw [spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation.zero_vanishing_error_bound.component_vanishing_pairing.pairing_invariant_when_component_zero E.w.toExt hm,
    weighted_sum_identity_weighted_sum_inequalities_3 E block_diagonal_matrix_house_bound_infrastructure m q q' X full_theorem_hypotheses_bundle infinite_place_coefficient_data hF Θ s h_main_implication_2 (by linarith)] at hb
  have hz : (0 : ℝ) < E.Z := by linarith [E.lower_bound_z]
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  linarith

end spectral_character_approximation.weighted_sum_inequalities

end

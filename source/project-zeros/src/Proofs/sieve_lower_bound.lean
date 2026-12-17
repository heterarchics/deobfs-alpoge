module
public import Proofs.sieve_construction
public import Proofs.filtration_measurable
public import Proofs.index_restriction_decomposition
public import Proofs.measurable_partition_fiber
public import Proofs.equivariant_lattice_pairing

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sieve_lower_bound_estimate (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ → ∀ j : Fin F.M,
      E.S.b F.Y_main (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q F.X)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.sieve_map_definition F.y F.q (reindex_2 F j)) (E.map_to_X_via_action (E.ℛ.sieve_map_definition F.constant_sigma_r F.q (reindex_2 F j))) := by
  intro κ k
  refine ⟨0, ?_⟩
  intro E _ F _ j
  obtain ⟨g, hg⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.conj F.unit_interval_measure (filtration_component_measurable F j)
  have h_g_le_x : loc_action g F.X = reindex_2 F j := congrArg (fun Z : product_finite_type → _ => fun ω => (Z ω).1) hg
  have hX : uniform_random_variable F.X := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) F.unit_interval_measure
  have hy : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m F.y :=
    ⟨F.m_ge_one, F.m_le_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds (E := E) fun τ j' => by
      unfold single_embedding_indicator
      split_ifs
      exacts [F.f_eval_valuation_le_one.trans F.r_le, Nat.zero_le _]⟩
  have hz : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m F.constant_sigma_r :=
    ⟨F.m_ge_one, F.m_le_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2,
      main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E
        (fun τ j' k' => main_energy_and_height_bounds.partition_weights_and_step_functions.weight_bounded_by_one_partition_fiber_structure E F.r (fun _ _ k'' => F.filtration_bound k'') τ j' k')
        (fun τ j' k' => main_energy_and_height_bounds.partition_weights_and_step_functions.weight_antitone_in_k E F.r (fun _ _ => F.sigma_antitone) τ j' k')
        (fun τ j' k' hk => main_energy_and_height_bounds.partition_weights_and_step_functions.weight_vanishes_beyond_r E _ (le_trans F.r_le hk) τ j')⟩
  have eval_mv_poly_map : E.ℛ.sieve_map_definition F.y F.q (reindex_2 F j) = g • F.Y_main := by
    rw [← h_g_le_x]
    exact ((E.ℛ.eqv hy F.adm) g F.X hX).symm
  have int_mv_polynomial_eval : E.ℛ.sieve_map_definition F.constant_sigma_r F.q (reindex_2 F j) = g • E.ℛ.sieve_map_definition F.constant_sigma_r F.q F.X := by
    rw [← h_g_le_x]
    exact ((E.ℛ.eqv hz F.adm) g F.X hX).symm
  have existence_special_eigenvector : ∀ u : E.w.W.M.F, E.map_to_X_via_action (g • u) = g • E.map_to_X_via_action u := by
    intro u
    unfold main_structure_spectral_character_approximation.map_to_X_via_action
    rw [← smul_comm g E.A u]
    exact dense_embedding_data.equivariant_linear_map (S := E.S) g _
  rw [eval_mv_poly_map, int_mv_polynomial_eval, existence_special_eigenvector, dense_embedding_data.S_b_invariant (S := E.S)]
  have one_point_weighted_sum_probabilistic_independence_bounds : (0 : ℝ) ≤ E.Z ^ k := pow_nonneg (le_trans (by norm_num) E.lower_bound_z) k
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.beta_pos_x.le (inv_nonneg.mpr one_point_weighted_sum_probabilistic_independence_bounds)
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds

end

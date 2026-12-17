module

public import Proofs.sieve_weighted_bounds
public import Proofs.equivariant_lattice_pairing

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.section_distance_inequality_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pushforward_measure (E : main_structure_spectral_character_approximation L) {m q : ℕ} [NeZero q] {a Θ : bounded_measurable_function L} (ha : E.parameter_size_constraints_complexity_degree_bounds m a q) (hΘ : E.parameter_size_constraints_complexity_degree_bounds m Θ q)
    (ξ : ℝ≥0) {X X' : product_finite_type → vec_mod_q E.w.D q} (hX : uniform_random_variable X) (hX' : uniform_random_variable X') :
    E.S.b (E.ℛ.sieve_map_definition a q X') (E.S.base_point (ξ • E.ℛ.sieve_map_definition Θ q X')) =
      E.S.b (E.ℛ.sieve_map_definition a q X) (E.S.base_point (ξ • E.ℛ.sieve_map_definition Θ q X)) := by
  obtain ⟨g, hg⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.uniform_random_variable.conj hX hX'
  subst hg
  have to_witness : ∀ {b : bounded_measurable_function L}, E.parameter_size_constraints_complexity_degree_bounds m b q → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m b := fun h =>
    ⟨h.1, h.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h.2.2.2.1⟩
  have h1 : E.ℛ.sieve_map_definition a q (entropy_decomposition_determinant.probabilistic_independence_bounds.loc_action g X) = g • E.ℛ.sieve_map_definition a q X :=
    ((E.ℛ.eqv (to_witness ha) ha.2.2.2.2) g X hX).symm
  have h2 : E.ℛ.sieve_map_definition Θ q (entropy_decomposition_determinant.probabilistic_independence_bounds.loc_action g X) = g • E.ℛ.sieve_map_definition Θ q X :=
    ((E.ℛ.eqv (to_witness hΘ) hΘ.2.2.2.2) g X hX).symm
  rw [h1, h2, ← entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_commute_probabilistic_independence_bounds, spectral_character_approximation.dense_embedding_data.equivariant_linear_map E.S, spectral_character_approximation.dense_embedding_data.S_b_invariant E.S]

end spectral_character_approximation.section_distance_inequality_bounds

end

module

public import Proofs.sieve_construction
public import Proofs.restricted_function_eval
public import Proofs.lattice_param_constraints

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.option_family_ramification
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ramification_pair_existence (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.construction_parameters_structure, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : product_finite_type → vec_mod_q E.w.D F.q,
      uniform_random_variable (fun ω => (X₀ ω, fun k => F.is_bounded_element_bounded_integer_matrix_constructions k ω)) →
      (E.ℛ.sieve_map_definition F.y F.q X₀, E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀) ∈ pair_set_spectral_character_approximation E.ℛ E.g ∧
        approximable_by_cones E.w.toExt {E.ℛ.sieve_map_definition F.y F.q X₀, E.ℛ.sieve_map_definition F.constant_sigma_r F.q X₀} {F.Y_sum_component, base_sieve_def F} := by
  intro κ
  obtain ⟨c2, h2⟩ := modular_reduction_counting_independence.reduction_preserves_relation (L := L)
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h3⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.existence_of_constants (L := L)
  refine ⟨max c2 matrix_divisibility_implies_subspace_preservation, fun E hE F _ X₀ hU => ?_⟩
  have implies_euclidean_plane : E.valid_encoding_structure_conditional_midpoint_protocol c2 := hE.mono (le_max_left _ _)
  have lie_adj_intertwining : E.valid_encoding_structure_conditional_midpoint_protocol matrix_divisibility_implies_subspace_preservation := hE.mono (le_max_right _ _)
  have h_z_pow_eq : E.parameter_size_constraints_complexity_degree_bounds F.m F.constant_sigma_r F.q := (h3 E lie_adj_intertwining F).1 F.constant_sigma_r (by simp) F.q (by simp)
  have hy₁ : E.parameter_size_constraints_complexity_degree_bounds F.m F.y F.q₁ := h2 E implies_euclidean_plane F.m 0 F.q F.q₁ F.y F.E_y F.E_zero_q1 F.q1_le_top
  have hs₁ : E.parameter_size_constraints_complexity_degree_bounds F.m F.s F.q₁ := h2 E implies_euclidean_plane F.m 0 F.q F.q₁ F.s F.E_s F.E_zero_q1 F.q1_le_top
  obtain ⟨hX, hXs, -⟩ := (indep_pair_iff_probabilistic_independence_bounds_3 (E := X₀) (E' := fun ω k => F.is_bounded_element_bounded_integer_matrix_constructions k ω)).1 hU
  obtain ⟨four_k_eq, -⟩ := (indep_pi_iff (E := F.is_bounded_element_bounded_integer_matrix_constructions)).1 hXs
  have to_witness : ∀ {a : bounded_measurable_function L} {q : ℕ}, E.parameter_size_constraints_complexity_degree_bounds F.m a q → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h.2.2.2.1⟩
  have hfix : ∀ a : bounded_measurable_function L, E.parameter_size_constraints_complexity_degree_bounds F.m a F.q₁ →
      stabilizer_of_coloring (fun ω j => F.is_bounded_element_bounded_integer_matrix_constructions j ω) (span_of_finset_pairwise Finset.univ fun j => E.ℛ.sieve_map_definition a F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions j)) := fun a ha =>
    sieve_data_structure_spectral_character_approximation.measurable_product_map hXs _ (fun j => E.ℛ.apply_satisfies (F.is_bounded_element_bounded_integer_matrix_constructions j) (to_witness ha) ha.2.2.2.2 (four_k_eq j))
      (fun j => E.ℛ.fix (F.is_bounded_element_bounded_integer_matrix_constructions j) (to_witness ha) ha.2.2.2.2 (four_k_eq j))
  refine ⟨⟨F.m, F.q, inferInstance, F.y, F.constant_sigma_r, X₀, F.m_ge_one, F.m_le_n, F.E_y.2.2.2.1, h_z_pow_eq.2.2.2.1, F.adm, hX,
    rfl⟩, ?_⟩
  refine dense_embedding_data.relation_transfer_between_types hU ?_ ?_
  · intro y hy
    rcases hy with rfl | hy
    · exact E.ℛ.fix X₀ (to_witness F.E_y) F.adm hX
    · rw [Set.mem_singleton_iff.1 hy]; exact E.ℛ.fix X₀ (to_witness h_z_pow_eq) F.adm hX
  · intro z hz
    rcases hz with rfl | hz
    · exact hfix F.y hy₁
    · rw [Set.mem_singleton_iff.1 hz]; exact hfix F.s hs₁

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.option_family_ramification

end

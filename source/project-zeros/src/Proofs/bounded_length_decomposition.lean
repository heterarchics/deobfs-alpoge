module

public import Proofs.folded_action_b_function

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {p : place_type_measure_minkowski_constructions L}

theorem origin_in_set_B : (filtration_data_field_galois_approximation.o : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) ∈ zero_locus_with_condition_set (h.block_diagonal_matrix_house_bound_infrastructure p) := by
  refine ⟨(h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul.rank_zero_eq_zero, (filtration_data_field_galois_approximation.o : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X).pt.2, 0, ?_⟩
  have e : (filtration_data_field_galois_approximation.o : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X).pt.1 = (h.block_diagonal_matrix_house_bound_infrastructure p).T.o := by
    show (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.o.pow Unit = (h.block_diagonal_matrix_house_bound_infrastructure p).T.o
    exact ring_like_structure_on_relation.sub_pow_unit_eq_id _
  have hm : (h.block_diagonal_matrix_house_bound_infrastructure p).T.o ∈ (h.block_diagonal_matrix_house_bound_infrastructure p).T.L Unit := e ▸ (filtration_data_field_galois_approximation.o : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X).pt.2
  have hz := ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity ((h.block_diagonal_matrix_house_bound_infrastructure p).T.pointwise_bound _ hm)
  rw [e]
  exact ⟨by rw [hz], by rw [neg_zero, hz]⟩

theorem galois_descent_data_galois_descent_heights.exists_bounded_length_decomposition {is_admissible_packing : Set h.W.M.F} {r' : ℝ} (hr' : 0 ≤ r')
    (h_sieve_bound_4 : ∀ z ∈ is_admissible_packing, is_zero_element z ∧ is_regular_point z ∧ norm_from_origin z ≤ r' ∧ ∃ I : Finset pair_index_type_entropy_decomposition_determinant, support_function_maximizer_membership I ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z)
    {k : ℕ} {Λ : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hΛ : Λ ∈ (field_bridge_data.busemann_structure_instance (h.block_diagonal_matrix_house_bound_infrastructure p)).reachable_set_iterate is_admissible_packing filtration_data_field_galois_approximation.o k) :
    ∃ s : galois_descent_data_galois_descent_heights h p, s.def_height_bounds_and_constructions_3 = Λ ∧ s.node_field_element.length ≤ k ∧ s.edge_length ≤ k * r' ∧ ∀ z ∈ s.node_field_element, z ∈ is_admissible_packing := by
  induction k generalizing Λ with
  | zero =>
    have e : Λ = filtration_data_field_galois_approximation.o := hΛ
    subst e
    exact ⟨⟨[], by simp, by simp, by simp⟩, rfl, by simp, by simp [galois_descent_data_galois_descent_heights.edge_length], by simp⟩
  | succ k ih =>
    obtain hΛ | ⟨n', hn', z, hz, rfl⟩ := hΛ
    · obtain ⟨s, h1, h2, h3, h4⟩ := ih hΛ
      refine ⟨s, h1, by omega, ?_, h4⟩
      push_cast
      linarith
    · obtain ⟨s, rfl, h2, h3, h4⟩ := ih hn'
      obtain ⟨hc, hb, hn, h_integrable_15⟩ := h_sieve_bound_4 z hz
      refine ⟨⟨s.node_field_element ++ [z], ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.shifted_inclusion_map w hw
        · rw [List.mem_singleton.1 hw]
          exact hc
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.bdd w hw
        · rw [List.mem_singleton.1 hw]
          exact hb
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.tail_span w hw
        · rw [List.mem_singleton.1 hw]
          exact h_integrable_15
      · show (s.node_field_element ++ [z]).foldl (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p)) filtration_data_field_galois_approximation.o = upper_set (h.block_diagonal_matrix_house_bound_infrastructure p) (s.node_field_element.foldl (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p)) filtration_data_field_galois_approximation.o) z
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      · simp only [List.length_append, List.length_singleton]
        omega
      · show ((s.node_field_element ++ [z]).map norm_from_origin).sum ≤ ((k + 1 : ℕ) : ℝ) * r'
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have h_g3_fixed : (s.node_field_element.map norm_from_origin).sum ≤ k * r' := h3
        push_cast
        linarith
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact h4 w hw
        · rw [List.mem_singleton.1 hw]
          exact hz

end spectral_character_approximation.matroid_extension

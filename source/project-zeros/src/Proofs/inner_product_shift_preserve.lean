module

public import Proofs.lattice_pairing_reduction

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data.inner_product_shift_preservation
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L}
  (S : dense_embedding_data h c p)

theorem inner_product_form_preserved_under_single_shift {u u' x t : h.W.M.F} (hu : field_galois_approximation.field_surj_onto h u) (hu' : field_galois_approximation.field_surj_onto h u') (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair u u')
    (hx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' x) (ht : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate u u' t) (e : inner_product_form (S.residual_map x) (S.residual_map t) = inner_product_form x t) :
    inner_product_form (S.residual_map x) (S.residual_map (t ⊞₂ u)) = inner_product_form x (t ⊞₂ u) := by
  obtain ⟨kt, -, scaling_factor_existence⟩ := map_preserves_kernel_and_addition S hu hu' h_le_two_s_minus_t ht
  obtain ⟨scalar_coefficient_map, fintype_index, -⟩ := map_preserves_kernel_and_addition S hu hu' h_le_two_s_minus_t hx
  rw [scaling_factor_existence, (map_preserves_pairing_lattice_pairing_reduction S hu hu' h_le_two_s_minus_t).additive_pairing kt scalar_coefficient_map, h_le_two_s_minus_t.additive_pairing ht hx, e, fintype_index]

theorem compatibility_preserved_under_list_fold {n n' : h.W.M.F} (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') {σ : Type} (u : σ → h.W.M.F) :
    ∀ l : List σ, (∀ i ∈ l, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (u i)) → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], _ => h_le_two_s_minus_t.between_const 0
  | a :: l, hl => h_le_two_s_minus_t.between_add_closed (hl a List.mem_cons_self)
      (compatibility_preserved_under_list_fold h_le_two_s_minus_t u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

theorem inner_product_form_preserved_under_list_fold_sum {σ : Type} (u u' : σ → h.W.M.F) (x : h.W.M.F) :
    ∀ l : List σ, l ≠ [] → (∀ i ∈ l, field_galois_approximation.field_surj_onto h (u i) ∧ field_galois_approximation.field_surj_onto h (u' i) ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (u i) (u' i) ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (u i) (u' i) x ∧ ∀ j ∈ l, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (u i) (u' i) (u j)) →
    inner_product_form (S.residual_map x) (S.residual_map ((l.map u).foldr (· ⊞₂ ·) 0)) = inner_product_form x ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], h0, _ => absurd rfl h0
  | [a], _, hl => by
      obtain ⟨hu, hu', h_le_two_s_minus_t, hx, -⟩ := hl a List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, op_zero_right]
      exact (map_preserves_kernel_and_addition S hu hu' h_le_two_s_minus_t hx).2.1
  | a :: b :: l, _, hl => by
      obtain ⟨hu, hu', h_le_two_s_minus_t, hx, hj⟩ := hl a List.mem_cons_self
      have ht : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (u a) (u' a) (((b :: l).map u).foldr (· ⊞₂ ·) 0) :=
        compatibility_preserved_under_list_fold h_le_two_s_minus_t u (b :: l) fun j hj' => hj j (List.mem_cons_of_mem _ hj')
      have ih := inner_product_form_preserved_under_list_fold_sum u u' x (b :: l) (List.cons_ne_nil _ _) fun i hi => by
        obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, primrec2_const_second⟩ := hl i (List.mem_cons_of_mem _ hi)
        exact ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, fun j hj' => primrec2_const_second j (List.mem_cons_of_mem _ hj')⟩
      rw [List.map_cons, List.foldr_cons, op_commutativity (u a)]
      exact inner_product_form_preserved_under_single_shift S hu hu' h_le_two_s_minus_t hx ht ih

theorem inner_product_form_preserved_under_finset_sum {σ : Type} (s : Finset σ) (u u' : σ → h.W.M.F) (x : h.W.M.F) (hs : s.Nonempty)
    (hg : ∀ i ∈ s, field_galois_approximation.field_surj_onto h (u i) ∧ field_galois_approximation.field_surj_onto h (u' i) ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (u i) (u' i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (u i) (u' i) x ∧
      ∀ j ∈ s, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (u i) (u' i) (u j)) :
    inner_product_form (S.residual_map x) (S.residual_map (span_of_finset_pairwise s u)) = inner_product_form x (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  refine inner_product_form_preserved_under_list_fold_sum S u u' x s.toList (fun h0 => hs.ne_empty (Finset.toList_eq_nil.1 h0)) fun i hi => ?_
  obtain ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, primrec2_const_second⟩ := hg i (Finset.mem_toList.1 hi)
  exact ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, fun j hj => primrec2_const_second j (Finset.mem_toList.1 hj)⟩

end spectral_character_approximation.dense_embedding_data.inner_product_shift_preservation

end

module

public import Proofs.graded_action_equivariance
public import Proofs.swap_pair_encoding_perm

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.swap_pair_encoding_permutation

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sigma_fixes_and_maps {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} (s : galois_descent_data_galois_descent_heights h p) (J₀ : Finset pair_index_type_entropy_decomposition_determinant)
    (hs : ∀ z ∈ s.node_field_element, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J₀ z) {I₀ J : Finset pair_index_type_entropy_decomposition_determinant} (hIJ : Disjoint I₀ J) :
    ∃ σ : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, (h.universal_parametrization_main p).map_X_group_action_on_points σ s.def_height_bounds_and_constructions_3 = s.def_height_bounds_and_constructions_3 ∧
      (∀ x : h.W.M.F, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₀ x → σ • (construct_from_ext h.toExt).φ x = (construct_from_ext h.toExt).φ x) ∧
      ∃ h_approx_field : Finset pair_index_type_entropy_decomposition_determinant, support_function_maximizer_membership h_approx_field ∧ Disjoint h_approx_field J₀ ∧
        ∀ x : h.W.M.F, renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 J x → renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 h_approx_field (σ • (construct_from_ext h.toExt).φ x) := by
  classical
  let pair_finset_map : h.W.M.F → Finset pair_index_type_entropy_decomposition_determinant := fun z => if hz : z ∈ s.node_field_element then (s.tail_span z hz).choose else ∅
  have root_support_disjoint : ∀ z ∈ s.node_field_element, support_function_maximizer_membership (pair_finset_map z) ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (pair_finset_map z) z := fun z hz => by
    simp only [pair_finset_map, dif_pos hz]
    exact (s.tail_span z hz).choose_spec
  let D : Finset pair_index_type_entropy_decomposition_determinant := J.image (pair_index_type_entropy_decomposition_determinant.pair_shift 0)
  let A : Finset pair_index_type_entropy_decomposition_determinant := J₀ ∪ (I₀ ∪ J).image (pair_index_type_entropy_decomposition_determinant.pair_shift 0) ∪ s.node_field_element.toFinset.biUnion pair_finset_map
  let c : ℕ := A.sup Prod.snd + 1
  have hA : ∀ n ∈ A, n.2 < c := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hn)
  have hDA : D ⊆ A := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨m, Finset.mem_union_right _ hm, rfl⟩))
  have hc : ∀ n ∈ D, n.2 < c := fun n hn => hA n (hDA hn)
  have hoff : ∀ n, pair_index_type_entropy_decomposition_determinant.pair_shift c n ∉ A := fun n hn =>
    absurd (hA _ hn) (not_lt.2 (Nat.left_le_pair c n.2))
  obtain ⟨σ, hσ⟩ := exists_permutation_disjoint_image D hc
  have h_aeval_eq_5 : Renaming σ.1 (D ∪ D.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) := (related_by_perm_on_finset.renaming hσ).1
  have comap_eq_p : Disjoint (D.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) A := by
    rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact hoff m hnA
  have hdisj : ∀ I : Finset pair_index_type_entropy_decomposition_determinant, I ⊆ A → Disjoint I D → Disjoint I (D ∪ D.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) :=
    fun I hI hID => Finset.disjoint_union_right.2 ⟨hID, (comap_eq_p.mono_right hI).symm⟩
  have hz : ∀ z ∈ s.node_field_element, σ • z = z := fun z hz => by
    obtain ⟨hF, hL⟩ := root_support_disjoint z hz
    refine hL σ _ h_aeval_eq_5 (hdisj _ ?_ ?_)
    · intro n hn
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, List.mem_toFinset.2 hz, hn⟩)
    · rw [Finset.disjoint_left]
      intro n hn h_n_le_d
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 h_n_le_d
      exact hF _ hn m rfl
  have h_foldr_zero : ∀ (l : List h.W.M.F) (n : (h.block_diagonal_matrix_house_bound_infrastructure p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X), (∀ z ∈ l, σ • z = z) →
      (h.universal_parametrization_main p).map_X_group_action_on_points σ n = n →
        (h.universal_parametrization_main p).map_X_group_action_on_points σ (l.foldl (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p)) n) = l.foldl (upper_set (h.block_diagonal_matrix_house_bound_infrastructure p)) n := by
    intro l
    induction l with
    | nil => intro n _ hn; exact hn
    | cons z l ih =>
      intro n hl hn
      simp only [List.foldl_cons]
      apply ih _ (fun z' hz' => hl z' (List.mem_cons_of_mem _ hz'))
      rw [action_commutes_with_approximation_and_galois_module_lifting (h.block_diagonal_matrix_house_bound_infrastructure p) (h.universal_parametrization_main p) ⟨h.W.act, h.W.log_bound_invariant⟩ (h.action_commutes_with_submodule_map p), hn]
      congr 1
      exact hl z (by simp)
  refine ⟨σ, h_foldr_zero s.node_field_element filtration_data_field_galois_approximation.o hz ((h.universal_parametrization_main p).action_fixes_base_point_group_action_on_points σ), ?_, D.image (pair_index_type_entropy_decomposition_determinant.pair_shift c), ?_, ?_, ?_⟩
  · intro x hx
    have hl := span_image_preservation (hd := ext_implies_approximation_and_galois_module_lifting h.toExt) hx
    refine hl σ _ h_aeval_eq_5 (hdisj _ ?_ ?_)
    · intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_union_left _ hm, rfl⟩))
    · rw [Finset.disjoint_left]
      intro n hn h_n_le_d
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', hm', he⟩ := Finset.mem_image.1 h_n_le_d
      obtain rfl := (pair_index_type_entropy_decomposition_determinant.shift_pair_injective he).2
      exact Finset.disjoint_left.1 hIJ hm hm'
  · intro n hn m he
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hn
    exact Nat.succ_ne_zero _ (pair_index_type_entropy_decomposition_determinant.shift_pair_injective he).1.symm
  · exact comap_eq_p.mono_right (fun n hn => Finset.mem_union_left _ (Finset.mem_union_left _ hn))
  · intro x hx
    have hl := span_image_preservation (hd := ext_implies_approximation_and_galois_module_lifting h.toExt) hx
    have h2 := renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.H_property (I := ∅) (I₁ := D) (by rw [Finset.empty_union]; exact hl) hσ
      (Finset.disjoint_empty_left _)
    rw [Finset.empty_union] at h2
    exact h2

end spectral_character_approximation.matroid_extension.swap_pair_encoding_permutation

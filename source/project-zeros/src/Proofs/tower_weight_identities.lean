module

public import Proofs.filter_construction_orthogonality
public import Proofs.row_update_invariants

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.tower_composition_and_weight_identities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

private theorem loc_composed_with_map {Γ Δ : Type} {X : product_finite_type → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

private theorem tower_composition_tower_composition_and_weight_identities {Γ Δ : Type} {X : product_finite_type → Γ} (hX : Loc X) (f : Γ → Δ) :
    stabilizer_of_coloring X (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (f ∘ X)) := by
  intro g hg
  refine W_Z_satisfies_predicate (loc_composed_with_map hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

private theorem inner_product_distributes_over_foldr {n n' : w.A.M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (u : ℕ → w.A.M.F) (l : List ℕ)
    (hu : ∀ i ∈ l, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (u i)) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (List.foldr (fun a b => box a b) 0 (l.map u)) ∧
      inner_product_form n (List.foldr (fun a b => box a b) 0 (l.map u)) = (l.map fun i => inner_product_form n (u i)).sum := by
  induction l with
  | nil => exact ⟨h.between_const 0, by simp [inner_zero_right_normed_cone_structure_3]⟩
  | cons a l ih =>
    obtain ⟨hk, hs⟩ := ih fun i hi => hu i (by simp [hi])
    have ha := hu a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.between_add_closed ha hk, by rw [h.weight_self_box_sum ha hk, hs]⟩

theorem tower_is_zero (B : partition_block) : (partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant B).step_mean = 0 := by
  have hIs : B.Is (Quotient.mk'' : product_finite_type → Quotient B.block_to_move) := Setoid.ker_mk_eq B.block_to_move
  rw [(partition_block.top_relation (W := w.A.toadmissible_structure_entropy_decomposition_determinant) B).step_mean, hIs.top, neg_eq_zero]
  exact (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid hIs.depends_on)).1

theorem weight_of_Y_equals_negative_sum_H {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : option_int_type) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : product_finite_type → Γ) (hX : uniform_random_variable X) (B : partition_block) (hB : B.Is X) :
    inner_product_form ((make_filter_object (w := w) m v T).Y X) (partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant B) =
      -∑ i ∈ Finset.range m, H (fun o => filter_truncation v i (T (X o))) := by
  have h_aeval_zero_2 : Loc X := hX.1
  have adelic_point_in_open := partition_block.top_relation (W := w.A.toadmissible_structure_entropy_decomposition_determinant) B
  have h_commutator_mem : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (partition_block.top w.A.toadmissible_structure_entropy_decomposition_determinant B) (partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant B)
      ((make_filter_object (w := w) m v T).Y X) :=
    partition_block.predicate_implies_measure_equality (modular_pair_constructions.is_implies_measurable hB (filter_construction_satisfies_property v T X hX))
  rw [adelic_point_in_open.pairing_antisymmetry_row_update_invariants h_commutator_mem, inner_symm_normed_cone_structure]
  congr 1
  have hk : ∀ i ∈ (Finset.range m).toList, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (partition_block.top w.A.toadmissible_structure_entropy_decomposition_determinant B)
      (partition_block.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant B) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o))) :=
    fun i _ => partition_block.predicate_implies_measure_equality (modular_pair_constructions.is_implies_measurable hB (tower_composition_tower_composition_and_weight_identities h_aeval_zero_2 (fun x => filter_truncation v i (T x))))
  change inner_product_form _ (span_of_finset_pairwise (Finset.range m) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => filter_truncation v i (T (X o))) = _
  unfold span_of_finset_pairwise
  rw [(inner_product_distributes_over_foldr adelic_point_in_open _ _ hk).2, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB.top]
  exact inner_W_eq_H h_aeval_zero_2 (modular_pair_constructions.loc_composed_measurable X (fun x => filter_truncation v i (T x)))

end spectral_character_approximation.Filter.tower_composition_and_weight_identities

module
public import Proofs.conditional_independence_swap
public import Proofs.field_pair_relation_properties
public import Proofs.equidistribution_independence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independent_family_orthogonality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem at_zero_field_independent_family_orthogonality (w : main_construction_data_additive_combinatorics_sieve L) (B : partition_block) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) 0 := by
  rw [(field_pair_satisfies_condition w.tomasking_structure B).step_partition_characterization]; simp

theorem integral_on_list_sum (w : main_construction_data_additive_combinatorics_sieve L) (B : partition_block) (l : List w.W.M.F)
    (h : ∀ x ∈ l, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) x) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simpa using at_zero_field_independent_family_orthogonality w B
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact field_pair_closed_under_addition w.tomasking_structure B (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem integral_on_finset_sum (w : main_construction_data_additive_combinatorics_sieve L) (B : partition_block) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) (u i)) : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  exact integral_on_list_sum w B _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h i

theorem valuation_zero_on_list_sum (w : main_construction_data_additive_combinatorics_sieve L) (B : partition_block) (l : List w.W.M.F)
    (h : ∀ x ∈ l, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) x) (h0 : ∀ x ∈ l, inner_product_form (B.tag_negate w.W) x = 0) :
    inner_product_form (B.tag_negate w.W) (l.foldr (· ⊞₂ ·) 0) = 0 := by
  have h_le_two_s_minus_t := (field_pair_satisfies_condition w.tomasking_structure B).symm
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := integral_on_list_sum w B l fun x hx => h x (by simp [hx])
    simp only [List.foldr_cons]
    rw [h_le_two_s_minus_t.weight_self_box_sum (h a (by simp)).symm hl.symm, h0 a (by simp),
      ih (fun x hx => h x (by simp [hx])) (fun x hx => h0 x (by simp [hx])), add_zero]

theorem valuation_zero_on_finset_sum (w : main_construction_data_additive_combinatorics_sieve L) (B : partition_block) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) (u i)) (h0 : ∀ i, inner_product_form (B.tag_negate w.W) (u i) = 0) :
    inner_product_form (B.tag_negate w.W) (span_of_finset_pairwise s u) = 0 := by
  unfold span_of_finset_pairwise
  refine valuation_zero_on_list_sum w B _ (fun x hx => ?_) fun x hx => ?_ <;>
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    first | exact h i | exact h0 i

theorem integral_of_constructed_element {w : main_construction_data_additive_combinatorics_sieve L} {c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.is_admissible_packing N) (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q w.D (N α)) (hL : uniform_random_variable (fun o α => AuxiliaryDataStructure α o)) (α : κ) (B : partition_block)
    (hB : B.Is (AuxiliaryDataStructure α)) (hoff : B.is_compatible_with (fun o (β : {β // β ≠ α}) => AuxiliaryDataStructure β o)) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) (K.U.combine_x N hN AuxiliaryDataStructure) := by
  haveI := w.tomasking_structure.toExt.is_dense_field_ext
  obtain ⟨hu, -⟩ := indep_pi_iff.1 hL
  obtain ⟨Λ, existence_special_eigenvector, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.combine_x N hN AuxiliaryDataStructure = span_of_finset_pairwise Finset.univ fun γ => Λ.part γ (AuxiliaryDataStructure γ) := (existence_special_eigenvector AuxiliaryDataStructure hL).symm
  rw [e]
  refine integral_on_finset_sum w B _ _ fun γ => ?_
  by_cases hγ : γ = α
  · subst hγ
    exact field_pair_implies_relation w.tomasking_structure B (modular_pair_constructions.is_implies_measurable hB (Λ.fix γ _ (hu γ)))
  · have boolean_component_weight : B.is_compatible_with (AuxiliaryDataStructure γ) := by
      refine ⟨hoff.1.comp (fun t => t ⟨γ, hγ⟩), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this ⟨γ, hγ⟩
    exact (admissibility_of w.tomasking_structure B (Λ.apply_satisfies γ _ (hu γ)) (stabilizer_of_coloring.sqrt_2 (Λ.fix γ _ (hu γ)) boolean_component_weight)).1

theorem integral_and_valuation_zero_of_constructed_element {w : main_construction_data_additive_combinatorics_sieve L} {c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c₂ cF sc g r_val σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.is_admissible_packing N) (AuxiliaryDataStructure : ∀ α, product_finite_type → vec_mod_q w.D (N α)) (hL : uniform_random_variable (fun o α => AuxiliaryDataStructure α o)) (B : partition_block)
    (hoff : B.is_compatible_with (fun o α => AuxiliaryDataStructure α o)) :
    step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) (K.U.combine_x N hN AuxiliaryDataStructure) ∧ inner_product_form (B.tag_negate w.W) (K.U.combine_x N hN AuxiliaryDataStructure) = 0 := by
  haveI := w.tomasking_structure.toExt.is_dense_field_ext
  obtain ⟨hu, -⟩ := indep_pi_iff.1 hL
  obtain ⟨Λ, existence_special_eigenvector, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.combine_x N hN AuxiliaryDataStructure = span_of_finset_pairwise Finset.univ fun γ => Λ.part γ (AuxiliaryDataStructure γ) := (existence_special_eigenvector AuxiliaryDataStructure hL).symm
  have hk : ∀ γ, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (B.top w.W) (B.tag_negate w.W) (Λ.part γ (AuxiliaryDataStructure γ)) ∧ inner_product_form (B.tag_negate w.W) (Λ.part γ (AuxiliaryDataStructure γ)) = 0 := by
    intro γ
    have boolean_component_weight : B.is_compatible_with (AuxiliaryDataStructure γ) := by
      refine ⟨hoff.1.comp (fun t => t γ), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this γ
    have h3 := admissibility_of w.tomasking_structure B (Λ.apply_satisfies γ _ (hu γ)) (stabilizer_of_coloring.sqrt_2 (Λ.fix γ _ (hu γ)) boolean_component_weight)
    exact ⟨h3.1, h3.2.2⟩
  rw [e]
  exact ⟨integral_on_finset_sum w B _ _ fun γ => (hk γ).1,
    valuation_zero_on_finset_sum w B _ _ (fun γ => (hk γ).1) fun γ => (hk γ).2⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_independent_family_orthogonality

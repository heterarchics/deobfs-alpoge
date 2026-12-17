import Proofs.computable_arithmetic_ops

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties Encodable implication_to

namespace computable_arithmetic_operations

variable {α β : Type} [Primcodable α] [Primcodable β] (D : arithmetically_definable_relation_axioms)
include D

theorem computable_function_extensionality (orbit_separation : eval_ring_homomorphism_properties) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : binary_tree φ) (hψ : binary_tree ψ) :
    bi_arithmetically_definable fun a x => φ a x = ψ a x := by
  have h2 := computable_bool_branch D hφ hψ
  refine ⟨congr_number_field_bounds_and_homogeneous_components_2 (combined_construction D h2 (l := fun _ => [true, false]) (Computable.const _)
      (semi_computable_mv_poly_root D orbit_separation (X 3 - X 1))) fun a x => ?_,
    congr_number_field_bounds_and_homogeneous_components_2 (combined_construction D h2 (l := fun _ => [true, false]) (Computable.const _)
      (semi_computable_mv_poly_nonroot D orbit_separation (X 3 - X 1))) fun a x => ?_⟩
  · simp only [map_sub, aeval_X, interleave_three_eq_y1, eval_at_one_gives_y0, sub_eq_zero]
    exact encode_pair_existence_iff (G := fun u v => u = v)
  · simp only [map_sub, aeval_X, interleave_three_eq_y1, eval_at_one_gives_y0, sub_eq_zero]
    exact encode_pair_existence_iff (G := fun u v => ¬ u = v)

omit D in
theorem computable_predicate_negation {R : α → (ℕ → ℂ) → Prop} (hR : bi_arithmetically_definable R) : bi_arithmetically_definable fun a x => ¬ R a x :=
  ⟨hR.2, congr_number_field_bounds_and_homogeneous_components_2 hR.1 fun _ _ => not_not.symm⟩

theorem computable_conjunction {R S : α → (ℕ → ℂ) → Prop} (hR : bi_arithmetically_definable R) (hS : bi_arithmetically_definable S) :
    bi_arithmetically_definable fun a x => R a x ∧ S a x :=
  ⟨D.and hR.1 hS.1, congr_number_field_bounds_and_homogeneous_components_2 (D.or hR.2 hS.2) fun _ _ => not_and_or.symm⟩

theorem computable_disjunction {R S : α → (ℕ → ℂ) → Prop} (hR : bi_arithmetically_definable R) (hS : bi_arithmetically_definable S) :
    bi_arithmetically_definable fun a x => R a x ∨ S a x :=
  ⟨D.or hR.1 hS.1, congr_number_field_bounds_and_homogeneous_components_2 (D.and hR.2 hS.2) fun _ _ => not_or.symm⟩

theorem computable_bounded_quantifier_list {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : bi_arithmetically_definable R) (hl : Computable l) :
    (bi_arithmetically_definable fun a x => ∀ b ∈ l a, R (a, b) x) ∧ bi_arithmetically_definable fun a x => ∃ b ∈ l a, R (a, b) x :=
  ⟨⟨D.all hR.1 hl, congr_number_field_bounds_and_homogeneous_components_2 (D.any hR.2 hl) fun _ _ => by simp⟩,
    ⟨D.any hR.1 hl, congr_number_field_bounds_and_homogeneous_components_2 (D.all hR.2 hl) fun _ _ => by simp⟩⟩

theorem computable_bounded_quantifier_nat {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (hR : bi_arithmetically_definable R) (hn : Computable n) :
    (bi_arithmetically_definable fun a x => ∀ i < n a, R (a, i) x) ∧ bi_arithmetically_definable fun a x => ∃ i < n a, R (a, i) x := by
  obtain ⟨h1, h2⟩ := computable_bounded_quantifier_list D hR (number_field_discriminant_height_bounds.computable_function_closure_3.nat_rank_implies_real_rank hn)
  exact ⟨⟨congr_number_field_bounds_and_homogeneous_components_2 h1.1 fun _ _ => by simp, congr_number_field_bounds_and_homogeneous_components_2 h1.2 fun _ _ => by simp⟩,
    ⟨congr_number_field_bounds_and_homogeneous_components_2 h2.1 fun _ _ => by simp, congr_number_field_bounds_and_homogeneous_components_2 h2.2 fun _ _ => by simp⟩⟩

theorem computable_fintype_quantifier {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {R : α × β → (ℕ → ℂ) → Prop}
    (he : computable_enumeration e) (hR : arithmetically_definable_computable_polynomial_axioms_and_schanuel R) :
    (arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∀ i, R (a, e a i) x) ∧ arithmetically_definable_computable_polynomial_axioms_and_schanuel fun a x => ∃ i, R (a, e a i) x := by
  obtain ⟨L, hL, h_measure_bound_3⟩ := he
  have hmem : ∀ a b, b ∈ L a ↔ ∃ i, e a i = b := fun a b => by
    rw [← Multiset.mem_coe, h_measure_bound_3]
    simp
  refine ⟨congr_number_field_bounds_and_homogeneous_components_2 (D.all hR hL) fun a x => ?_, congr_number_field_bounds_and_homogeneous_components_2 (D.any hR hL) fun a x => ?_⟩
  · simp only [hmem, forall_exists_index, forall_apply_eq_imp_iff]
  · simp only [hmem, exists_exists_eq_and]

end computable_arithmetic_operations

theorem computable_predicate_class_instance : computable_arithmetic_operations := fun orbit_separation group_action_orbit_separation D =>
  { comp := fun hφ hf boolean_component_weight => computable_arithmetic_operations.computable_reindex D hφ hf boolean_component_weight
    var := fun hf => computable_arithmetic_operations.computable_sequence_indexing D group_action_orbit_separation hf
    int := fun hf => computable_arithmetic_operations.computable_integer_coection D group_action_orbit_separation hf
    val := fun hc hφ => computable_arithmetic_operations.computable_tuple_from_computable_components D group_action_orbit_separation hc hφ
    add := fun hφ hψ => computable_arithmetic_operations.computable_addition_computable_arithmetic_operations D orbit_separation hφ hψ
    sub := fun hφ hψ => computable_arithmetic_operations.computable_subtraction_computable_arithmetic_operations D orbit_separation hφ hψ
    mul := fun hφ hψ => computable_arithmetic_operations.computable_multiplication D orbit_separation hφ hψ
    div := fun hφ hψ => computable_arithmetic_operations.computable_division D orbit_separation hφ hψ
    pow := fun hφ hn => computable_arithmetic_operations.computable_natural_power D group_action_orbit_separation hφ hn
    ite := fun hb hφ hψ => computable_arithmetic_operations.computable_if_pred D hb hφ hψ
    cons := fun hφ hψ => computable_arithmetic_operations.computable_nat_recursion D hφ hψ
    pick := fun hT hψ => computable_arithmetic_operations.computable_list_indexing D group_action_orbit_separation hT hψ
    sum := fun hφ hl => computable_arithmetic_operations.computable_list_sum_computable_arithmetic_operations D hφ hl
    prod := fun hφ hl => computable_arithmetic_operations.computable_list_prod_computable_arithmetic_operations D hφ hl
    det := fun hn hφ => computable_arithmetic_operations.computable_matrix_det D group_action_orbit_separation hn hφ
    tree_weight_function := fun he hφ => computable_arithmetic_operations.computable_fintype_sum_prod D he hφ
    eq := fun hφ hψ => computable_arithmetic_operations.computable_function_extensionality D orbit_separation hφ hψ
    not := fun hR => computable_arithmetic_operations.computable_predicate_negation hR
    and := fun hR hS => computable_arithmetic_operations.computable_conjunction D hR hS
    or := fun hR hS => computable_arithmetic_operations.computable_disjunction D hR hS
    h_param_thm := fun hR hl => computable_arithmetic_operations.computable_bounded_quantifier_list D hR hl
    below := fun hR hn => computable_arithmetic_operations.computable_bounded_quantifier_nat D hR hn
    h_lemma := fun he hR => computable_arithmetic_operations.computable_fintype_quantifier D he hR }

end bounded_height_framework.computable_polynomial_axioms_and_schanuel

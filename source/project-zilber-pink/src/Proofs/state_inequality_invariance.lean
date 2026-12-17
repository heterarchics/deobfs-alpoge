module

public import Proofs.structure_isomorphism
public import Proofs.grothendieck_group_extension
public import Proofs.validity_preservation

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient

variable {ρ κ ρ' κ' : Type} {I : Finset Nat_index_type} {E : Finset ℝ} {q J : functional_on_states_type Nat_index_type} {ℓ : ℕ}

private theorem matroid_isomorphism.valid [DecidableEq ρ] [DecidableEq ρ'] {Q : path_x Nat_index_type → Prop}
    {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} (hI : matroid_isomorphism s s') (hs : s.is_basis_x Q) : s'.is_basis_x Q := by
  obtain ⟨e, g, h⟩ := hI
  refine ⟨fun i => by simpa [h.x] using hs.1 (g.symm i), fun j => ?_⟩
  obtain ⟨i, hi⟩ := hs.2 (e.symm j)
  exact ⟨g i, fun j' => by simpa [h.v] using hi (e.symm j')⟩

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'}

theorem bounded_difference_implies_relation (hq : matrix_reduction_property I E q) (hs : s.is_basis_x (modular_action_structure I E)) (hs' : s'.is_basis_x (modular_action_structure I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : zeta_measure_structure Nat_index_type ρ₁ κ₁), t.is_basis_x (modular_action_structure I E) → q (s.height_sum_le_bounded_arithmetic_instances_3 t) ≤ q (s'.height_sum_le_bounded_arithmetic_instances_3 t) + c) :
    projection_pair_data (eval_on_quotient q) (zmod_char_group_homomorphism hs) (zmod_char_group_homomorphism hs') c := fun u => local_data_structure_local_embedding_approximation_2.lift_equiv u fun ht => by
  rw [multiset_sum_additivity, multiset_sum_additivity, additive_hom_multiset_sum hq, additive_hom_multiset_sum hq]
  exact h _ ht

theorem decomposition_below_low (hs : s.is_basis_x (modular_action_structure I E)) : ∃ (x : ρ → path_x Nat_index_type) (β : ρ → ℝ)
    (hx : ∀ j, modular_action_structure I E (x j)),
    ∀ q : functional_on_states_type Nat_index_type, matrix_reduction_property I E q → projection_pair_data (eval_on_quotient q) (zmod_char_group_homomorphism (indexed_family_preserves_Q hx β)) (zmod_char_group_homomorphism hs) 0 := by
  choose g hg using hs.2
  have hA : structure_equivalence_section_bundle_quotient (zeta_measure_structure.sup_of_scaled_elements (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => ((hg i j).trans Matrix.one_apply.symm).symm, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 (g j),
    fun q hq => bounded_difference_implies_relation hq _ hs fun t ht => ?_⟩
  rw [add_zero]
  exact structure_equivalence_section_bundle_quotient.le (e := .sumCongr (.refl _) (.refl _)) hq
    (add_preserves_property_q (indexed_family_preserves_Q (fun j => hs.1 (g j)) _) ht) (add_preserves_property_q hs ht) (hA.height_sum_le_bounded_arithmetic_instances_3 (.identity_2 t))

theorem equivalence_preserves_inequality (hq : matrix_reduction_property I E q) (hs : s.is_basis_x (modular_action_structure I E)) (hs' : s'.is_basis_x (modular_action_structure I E))
    {p : Matrix ρ' ρ ℤ} {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1)
    (h₂ : p' * p = 1) (boolean_component_weight : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) :
    projection_pair_data (eval_on_quotient q) (zmod_char_group_homomorphism hs') (zmod_char_group_homomorphism hs) 0 := by
  refine bounded_difference_implies_relation hq hs' hs fun t ht => ?_
  classical
  rw [add_zero]
  refine hq _ _ (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1)
    (Matrix.fromBlocks m 0 0 1) (add_preserves_property_q hs ht) (add_preserves_property_q hs' ht) ?_ ?_ ?_ ?_
  iterate 3 simp [Matrix.fromBlocks_multiply, h₁, h₂, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, boolean_component_weight]
  · rintro (i | i) (i' | i') h
    · exact hm i i' h
    · exact (h rfl).elim
    · exact (h rfl).elim
    · obtain rfl : i = i' := by by_contra kernel_nonzero; exact h (Matrix.one_apply_ne kernel_nonzero)
      exact ⟨rfl, le_rfl⟩

theorem composite_state_inequality (hq : matrix_reduction_property I E q) (distance_triangle_ineq : composition_inequality I E q) (hs : s.is_basis_x (modular_action_structure I E))
    (hs' : s'.is_basis_x (modular_action_structure I E)) {u : Matrix ρ κ' ℤ} (hu : (s.extract_fin_option u s').is_basis_x (modular_action_structure I E)) :
    projection_pair_data (eval_on_quotient q) (zmod_char_group_homomorphism (add_preserves_property_q hs hs')) (zmod_char_group_homomorphism hu) 0 := by
  refine bounded_difference_implies_relation hq _ hu fun t ht => ?_
  have hA : matroid_isomorphism ((s.extract_fin_option u s').height_sum_le_bounded_arithmetic_instances_3 t) (s.extract_fin_option (Matrix.fromCols u 0) (s'.height_sum_le_bounded_arithmetic_instances_3 t)) :=
    ⟨Equiv.sumAssoc _ _ _, Equiv.sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩
  have hB := hA.valid (add_preserves_property_q hu ht)
  rw [add_zero, matroid_isomorphism.eq hq (add_preserves_property_q (add_preserves_property_q hs hs') ht) (add_preserves_property_q hs (add_preserves_property_q hs' ht))
    (pair_associativity_up_to_equivalence s s' t), matroid_isomorphism.eq hq (add_preserves_property_q hu ht) hB hA]
  exact distance_triangle_ineq _ _ _ hs (add_preserves_property_q hs' ht) hB

theorem evaluation_invariance_under_elementary_op [DecidableEq κ] (hprime : level_preservation_property I E q ℓ) (hs : s.is_basis_x (modular_action_structure I E))
    (hs' : s'.is_basis_x (modular_action_structure I E)) {i : κ} (hi : (s.column_update i ℓ 1).is_basis_x (modular_action_structure I E)) :
    q ((s.column_update i ℓ 1).height_sum_le_bounded_arithmetic_instances_3 s') = q (s.height_sum_le_bounded_arithmetic_instances_3 s') := by
  classical
  have e : (s.column_update i ℓ 1).height_sum_le_bounded_arithmetic_instances_3 s' = (s.height_sum_le_bounded_arithmetic_instances_3 s').column_update (.inl i) ℓ 1 := by
    simp only [zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, zeta_measure_structure.column_update]
    congr 1 <;> funext j <;> rcases j with j | j <;> try (funext k; rcases k with k | k)
    all_goals simp [Matrix.fromBlocks]
  rw [e]
  exact hprime _ _ (add_preserves_property_q hs hs') (e ▸ add_preserves_property_q hi hs')

end rel

variable {Δ : local_data_structure_local_embedding_approximation_2 I E →+ ℝ} (hΔ : ∀ a b c, projection_pair_data (eval_on_quotient q) a b c → Δ a ≤ Δ b + c)

theorem additive_character_yields_valid_function (Δ : local_data_structure_local_embedding_approximation_2 I E →+ ℝ) : f_additivity I E (reconstruct_function_from_quotient Δ) := by
  intro _ _ _ _ _ _ _ _ _ _ s s' hs hs'
  beta_reduce
  rw [additive_map_multiset_sum _ hs, additive_map_multiset_sum _ hs', additive_map_multiset_sum _ (add_preserves_property_q hs hs'),
    ← map_add, multiset_sum_additivity]

include hΔ

theorem constant_shift_preserved_under_delta (hq : matrix_reduction_property I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s₁ s₂ : zeta_measure_structure Nat_index_type ρ κ} (h₁ : s₁.is_basis_x (modular_action_structure I E)) (h₂ : s₂.is_basis_x (modular_action_structure I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : zeta_measure_structure Nat_index_type ρ₁ κ₁),
      t.is_basis_x (modular_action_structure I E) → q (s₁.height_sum_le_bounded_arithmetic_instances_3 t) = q (s₂.height_sum_le_bounded_arithmetic_instances_3 t) + c) :
    reconstruct_function_from_quotient Δ s₁ = reconstruct_function_from_quotient Δ s₂ + c := by
  rw [additive_map_multiset_sum _ h₁, additive_map_multiset_sum _ h₂]
  refine le_antisymm (hΔ _ _ _ (bounded_difference_implies_relation hq h₁ h₂ fun t ht => (h t ht).le)) ?_
  have := hΔ _ _ _ (bounded_difference_implies_relation hq h₂ h₁ (c := -c) fun t ht => by linarith [h t ht])
  linarith

theorem constant_shift_composition (hq : matrix_reduction_property I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s₁ s₂ : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'}
    (h₁ : s₁.is_basis_x (modular_action_structure I E)) (h₂ : s₂.is_basis_x (modular_action_structure I E)) (hs' : s'.is_basis_x (modular_action_structure I E))
    {c : ℝ} (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁]
      (t : zeta_measure_structure Nat_index_type ρ₁ κ₁), t.is_basis_x (modular_action_structure I E) → q (s₁.height_sum_le_bounded_arithmetic_instances_3 t) = q (s₂.height_sum_le_bounded_arithmetic_instances_3 t) + c) :
    reconstruct_function_from_quotient Δ (s₁.height_sum_le_bounded_arithmetic_instances_3 s') = reconstruct_function_from_quotient Δ (s₂.height_sum_le_bounded_arithmetic_instances_3 s') + c := by
  linarith [additive_character_yields_valid_function Δ _ _ h₁ hs', additive_character_yields_valid_function Δ _ _ h₂ hs', constant_shift_preserved_under_delta hΔ hq h₁ h₂ h]

theorem delta_bounded_by_q (hq : matrix_reduction_property I E q) (hsub : f_subadditivity I E q) [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) : reconstruct_function_from_quotient Δ s ≤ q s := by
  have h := hΔ (zmod_char_group_homomorphism hs) 0 (q s) fun u => local_data_structure_local_embedding_approximation_2.lift_equiv u fun ht => by
    rw [multiset_sum_additivity, local_data_structure_local_embedding_approximation_2.additive_monoid_zero_left, additive_hom_multiset_sum hq, additive_hom_multiset_sum hq, add_comm]
    exact hsub _ _ hs ht
  rw [additive_map_multiset_sum _ hs]
  simpa using h

theorem delta_inherits_property (hq : all_properties_bundle I E q J ℓ) (hsub : f_subadditivity I E q) : all_properties_bundle I E (reconstruct_function_from_quotient Δ) J ℓ where
  mono := by
    intro _ _ _ _ _ _ _ _ _ _ s s' p p' m hs hs' h₁ h₂ boolean_component_weight hm
    simpa [additive_map_multiset_sum _ hs, additive_map_multiset_sum _ hs'] using hΔ _ _ _ (equivalence_preserves_inequality hq.mono hs hs' h₁ h₂ boolean_component_weight hm)
  three_way_shifted_sum := by
    intro _ _ _ _ _ _ _ _ _ _ s u s' hs hs' hu
    simpa [additive_map_multiset_sum _ hu, additive_map_multiset_sum _ (add_preserves_property_q hs hs')] using
      hΔ _ _ _ (composite_state_inequality hq.mono hq.three_way_shifted_sum hs hs' hu)
  prime := by
    intro _ _ _ _ _ _ s i hs hi
    exact (constant_shift_preserved_under_delta hΔ hq.mono hi hs fun t ht =>
      (evaluation_invariance_under_elementary_op hq.prime hs ht hi).trans (add_zero _).symm).trans (add_zero _)
  move := by
    intro _ _ _ _ _ _ _ _ _ _ s s' g hs hs' hg
    refine (constant_shift_composition hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm).trans (add_zero _)
    exact ⟨fun i => renaming_preserves_validity (hs.1 i) hg, hs.2⟩
  context := by
    intro _ _ _ _ _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h₁ hx' h₂ hI hI₁ hI₂
    refine (constant_shift_composition hΔ hq.mono ?_ hs hs' fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht h₁ hx' h₂ hI hI₁ hI₂).trans (add_zero _).symm).trans
      (add_zero _)
    exact ⟨fun i => addition_preserves_validity (hs.1 i) hx', hs.2⟩
  raise := by
    intro _ _ _ _ _ _ _ _ _ _ s s' c hs hs'
    refine constant_shift_composition hΔ hq.mono ?_ hs hs' fun t ht => hq.raise s t c hs ht
    exact hs
  le := by
    intro _ _ _ _ _ s hs
    exact (delta_bounded_by_q hΔ hq.mono hsub hs).trans (hq.le s hs)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient

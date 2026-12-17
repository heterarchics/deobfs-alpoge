module

public import Proofs.structure_equivalence_bundle
public import Proofs.grothendieck_shift_extension
public import Proofs.renaming_fiber_properties

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient

variable {ρ κ ρ' κ' : Type} {I : Finset Nat_index_type} {E : Finset ℝ} {q J : functional_on_states_type Nat_index_type} {ℓ : ℕ}

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : zeta_function_structure Nat_index_type ρ κ}
  {s' : zeta_function_structure Nat_index_type ρ' κ'}

theorem height_comparison_bound_section_bundle_quotient (hq : monotone_under_isomorphism I E q) (hs : s.is_basis_x (modular_action_structure I E)) (hs' : s'.is_basis_x (modular_action_structure I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : zeta_function_structure Nat_index_type ρ₁ κ₁), t.is_basis_x (modular_action_structure I E) →
      q (s.eval_finset_sum_valuation_height_bounds_5 t) ≤ q (s'.eval_finset_sum_valuation_height_bounds_5 t) + c) : uniform_shift_bound_section_bundle_quotient (eval_on_quotient q) (mk_word hs) (mk_word hs') c := fun u =>
  u.is_unit_of_is_unit_submodule fun ht => by
    rw [add_mk_quotient, add_mk_quotient, eval_mk_quotient_eq hq, eval_mk_quotient_eq hq]
    exact h _ ht

theorem height_equality_existence (hs : s.is_basis_x (modular_action_structure I E)) : ∃ (x : ρ → path_x Nat_index_type) (β : ρ → ℝ) (hx : ∀ j, modular_action_structure I E (x j)),
    ∀ q : functional_on_states_type Nat_index_type, monotone_under_isomorphism I E q → uniform_shift_bound_section_bundle_quotient (eval_on_quotient q) (mk_word (satisfies_of_family hx β)) (mk_word hs) 0 := by
  choose g hg using hs.2
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 _, fun q hq => height_comparison_bound_section_bundle_quotient hq _ _ fun t ht => ?_⟩
  have h : structure_equivalence_section_bundle_quotient (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hg i j).symm, fun _ => rfl, fun _ => rfl⟩
  rw [add_zero]
  exact structure_equivalence_section_bundle_quotient.le hq (valid_closed_under_join (satisfies_of_family (fun j => hs.1 _) _) ht) (valid_closed_under_join hs ht)
    (e := (Equiv.refl ρ).sumCongr (.refl _)) (h.eval_finset_sum_valuation_height_bounds_5 (structure_equivalence_section_bundle_quotient.Le_refl t))

theorem height_equality_via_matrix_invertibility (hq : monotone_under_isomorphism I E q) (hs : s.is_basis_x (modular_action_structure I E)) (hs' : s'.is_basis_x (modular_action_structure I E)) {p : Matrix ρ' ρ ℤ}
    {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1) (h₂ : p' * p = 1) (boolean_component_weight : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : uniform_shift_bound_section_bundle_quotient (eval_on_quotient q) (mk_word hs') (mk_word hs) 0 := by
  classical
  refine height_comparison_bound_section_bundle_quotient hq _ _ fun t ht => ?_
  rw [add_zero]
  refine hq (s.eval_finset_sum_valuation_height_bounds_5 t) (s'.eval_finset_sum_valuation_height_bounds_5 t) (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1) (Matrix.fromBlocks m 0 0 1)
    (valid_closed_under_join hs ht) (valid_closed_under_join hs' ht) ?_ ?_ ?_ ?_
  · simp [Matrix.fromBlocks_multiply, h₁]
  · simp [Matrix.fromBlocks_multiply, h₂]
  · simp [zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object, Matrix.fromBlocks_multiply, boolean_component_weight]
  · rintro (i | i) (i' | i') hi
    · exact hm i i' hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · obtain rfl : i = i' := by
        by_contra kernel_nonzero
        exact hi (Matrix.one_apply_ne kernel_nonzero)
      exact ⟨rfl, le_rfl⟩

theorem height_equality_via_composite_section (hq : monotone_under_isomorphism I E q) (distance_triangle_ineq : monotone_under_combination I E q) (hs : s.is_basis_x (modular_action_structure I E)) (hs' : s'.is_basis_x (modular_action_structure I E))
    {u : Matrix ρ κ' ℤ} (hu : (s.transport_object u s').is_basis_x (modular_action_structure I E)) :
    uniform_shift_bound_section_bundle_quotient (eval_on_quotient q) (mk_word (valid_closed_under_join hs hs')) (mk_word hu) 0 := by
  refine height_comparison_bound_section_bundle_quotient hq _ _ fun {ρ₁ κ₁} _ _ _ t ht => ?_
  have hiso : structure_equivalence_section_bundle_quotient ((s.transport_object u s').eval_finset_sum_valuation_height_bounds_5 t) (s.transport_object (Matrix.fromCols u 0) (s'.eval_finset_sum_valuation_height_bounds_5 t)) (Equiv.sumAssoc _ _ _)
      (Equiv.sumAssoc _ _ _) :=
    ⟨by rintro ((j | j) | j) ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl⟩
  have boolean_component_weight : (s.transport_object (Matrix.fromCols u 0) (s'.eval_finset_sum_valuation_height_bounds_5 t)).is_basis_x (modular_action_structure I E) := by
    refine ⟨(valid_closed_under_join hs (valid_closed_under_join hs' ht)).1, fun j => ?_⟩
    obtain ⟨i, hi⟩ := (valid_closed_under_join hu ht).2 ((Equiv.sumAssoc _ _ _).symm j)
    refine ⟨Equiv.sumAssoc _ _ _ i, fun j' => ?_⟩
    obtain ⟨j', rfl⟩ := (Equiv.sumAssoc ρ ρ' ρ₁).surjective j'
    rw [← hiso.v, hi]
    simp only [Equiv.eq_symm_apply]
  rw [add_zero, (structure_sum_assoc s s' t).eq hq (valid_closed_under_join (valid_closed_under_join hs hs') ht) (valid_closed_under_join hs (valid_closed_under_join hs' ht)),
    matroid_isomorphism.eq hq (valid_closed_under_join hu ht) boolean_component_weight ⟨_, _, hiso⟩]
  exact distance_triangle_ineq _ _ _ hs (valid_closed_under_join hs' ht) boolean_component_weight

theorem height_invariance_under_modification [DecidableEq κ] (hprime : invariance_under_column_op I E q ℓ) (hs : s.is_basis_x (modular_action_structure I E))
    (hs' : s'.is_basis_x (modular_action_structure I E)) {i : κ} (hi : (s.column_update i ℓ 1).is_basis_x (modular_action_structure I E)) :
    q ((s.column_update i ℓ 1).eval_finset_sum_valuation_height_bounds_5 s') = q (s.eval_finset_sum_valuation_height_bounds_5 s') := by
  classical
  have e : (s.column_update i ℓ 1).eval_finset_sum_valuation_height_bounds_5 s' = (s.eval_finset_sum_valuation_height_bounds_5 s').column_update (.inl i) ℓ 1 := by
    simp only [zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object, zeta_function_structure.column_update]
    congr 1
    · ext (j | j) (i' | i') <;> simp <;> rfl
    · ext (i' | i') <;> simp
  rw [e]
  exact hprime _ _ (valid_closed_under_join hs hs') (e ▸ valid_closed_under_join hi hs')

end rel

variable {Δ : local_data_structure_local_embedding_approximation_2 I E →+ ℝ} (hΔ : ∀ a b c, uniform_shift_bound_section_bundle_quotient (eval_on_quotient q) a b c → Δ a ≤ Δ b + c)

theorem additive_map_yields_height_function (Δ : local_data_structure_local_embedding_approximation_2 I E →+ ℝ) : additivity_of_f_on_disjoint_structures I E (reconstruct_function_from_quotient Δ) := fun s s' hs hs' => by
  beta_reduce
  rw [eval_eq_delta_of_section _ (valid_closed_under_join hs hs'), eval_eq_delta_of_section _ hs, eval_eq_delta_of_section _ hs', ← add_mk_quotient, map_add]

include hΔ

theorem entropy_shift_constant (hq : monotone_under_isomorphism I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s₁ s₂ : zeta_function_structure Nat_index_type ρ κ}
    (h₁ : s₁.is_basis_x (modular_action_structure I E)) (h₂ : s₂.is_basis_x (modular_action_structure I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : zeta_function_structure Nat_index_type ρ₁ κ₁), t.is_basis_x (modular_action_structure I E) →
      q (s₁.eval_finset_sum_valuation_height_bounds_5 t) = q (s₂.eval_finset_sum_valuation_height_bounds_5 t) + c) : reconstruct_function_from_quotient Δ s₁ = reconstruct_function_from_quotient Δ s₂ + c := by
  have h₃ := hΔ _ _ _ (height_comparison_bound_section_bundle_quotient hq h₁ h₂ fun t ht => (h t ht).le)
  have h₄ := hΔ _ _ (-c) (height_comparison_bound_section_bundle_quotient hq h₂ h₁ fun t ht => by linarith [h t ht])
  rw [eval_eq_delta_of_section _ h₁, eval_eq_delta_of_section _ h₂]
  linarith

theorem entropy_shift_constant_eval (hq : monotone_under_isomorphism I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] {s₁ s₂ : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (h₁ : s₁.is_basis_x (modular_action_structure I E)) (h₂ : s₂.is_basis_x (modular_action_structure I E))
    (hs' : s'.is_basis_x (modular_action_structure I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : zeta_function_structure Nat_index_type ρ₁ κ₁), t.is_basis_x (modular_action_structure I E) →
      q (s₁.eval_finset_sum_valuation_height_bounds_5 t) = q (s₂.eval_finset_sum_valuation_height_bounds_5 t) + c) : reconstruct_function_from_quotient Δ (s₁.eval_finset_sum_valuation_height_bounds_5 s') = reconstruct_function_from_quotient Δ (s₂.eval_finset_sum_valuation_height_bounds_5 s') + c := by
  have e₁ : reconstruct_function_from_quotient Δ (s₁.eval_finset_sum_valuation_height_bounds_5 s') = reconstruct_function_from_quotient Δ s₁ + reconstruct_function_from_quotient Δ s' := additive_map_yields_height_function Δ _ _ h₁ hs'
  have e₂ : reconstruct_function_from_quotient Δ (s₂.eval_finset_sum_valuation_height_bounds_5 s') = reconstruct_function_from_quotient Δ s₂ + reconstruct_function_from_quotient Δ s' := additive_map_yields_height_function Δ _ _ h₂ hs'
  rw [e₁, e₂, entropy_shift_constant hΔ hq h₁ h₂ h, add_right_comm]

theorem entropy_le_q (hq : monotone_under_isomorphism I E q) (hsub : subadditivity_indexed_norm_entropy_fiber_2 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) : reconstruct_function_from_quotient Δ s ≤ q s := by
  have h : uniform_shift_bound_section_bundle_quotient (eval_on_quotient q) (mk_word hs) 0 (q s) := fun u => u.is_unit_of_is_unit_submodule fun ht => by
    rw [zero_add, add_mk_quotient, eval_mk_quotient_eq hq, eval_mk_quotient_eq hq, add_comm]
    exact hsub _ _ hs ht
  rw [eval_eq_delta_of_section _ hs]
  simpa using hΔ _ _ _ h

theorem entropy_is_quasi_additive (hq : all_properties_bundle I E q J ℓ) (hsub : subadditivity_indexed_norm_entropy_fiber_2 I E q) : all_properties_bundle I E (reconstruct_function_from_quotient Δ) J ℓ where
  mono s s' p p' m hs hs' h₁ h₂ boolean_component_weight hm := by
    beta_reduce
    rw [eval_eq_delta_of_section _ hs, eval_eq_delta_of_section _ hs']
    simpa using hΔ _ _ _ (height_equality_via_matrix_invertibility hq.mono hs hs' h₁ h₂ boolean_component_weight hm)
  triangular_map s u s' hs hs' hu := by
    beta_reduce
    rw [eval_eq_delta_of_section _ (valid_closed_under_join hs hs'), eval_eq_delta_of_section _ hu]
    simpa using hΔ _ _ _ (height_equality_via_composite_section hq.mono hq.triangular_map hs hs' hu)
  prime s i hs hi := by
    simpa using entropy_shift_constant hΔ hq.mono hi hs (c := 0) fun t ht => by rw [height_invariance_under_modification hq.prime hs ht hi, add_zero]
  move s s' g hs hs' hg := by
    have boolean_component_weight : (s.map_tuples (path_x.move g)).is_basis_x (modular_action_structure I E) := ⟨fun i => renaming_preserves_membership (hs.1 i) hg, hs.2⟩
    simpa using entropy_shift_constant_eval hΔ hq.mono boolean_component_weight hs hs' (c := 0) fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm
  context s s' I₁ I₂ x' hs hs' hon hx hx' hd h₁ h₂ := by
    have boolean_component_weight : (s.map_tuples fun x => x.add x').is_basis_x (modular_action_structure I E) := ⟨fun i => renaming_preserves_addition (hs.1 i) hx, hs.2⟩
    simpa using entropy_shift_constant_eval hΔ hq.mono boolean_component_weight hs hs' (c := 0) fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht hon hx hx' hd h₁ h₂).trans (add_zero _).symm
  raise s s' c hs hs' :=
    entropy_shift_constant_eval hΔ hq.mono (s₁ := s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c) hs hs hs' fun t ht => hq.raise s t c hs ht
  le s hs := (entropy_le_q hΔ hq.mono hsub hs).trans (hq.le s hs)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient

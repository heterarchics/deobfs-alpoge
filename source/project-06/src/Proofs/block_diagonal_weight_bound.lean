module

public import Proofs.structure_equivalence_bundle

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient

variable {ρ κ ρ' κ' : Type} {I : Finset Nat_index_type} {E : Finset ℝ} {J : functional_on_states_type Nat_index_type} {W : ℝ}

def equiv_structure [Fintype ρ] [Fintype κ] (J : functional_on_states_type Nat_index_type) (W : ℝ) (s : zeta_function_structure Nat_index_type ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, convexity_wrt_functional J s sh → doubly_stochastic_support s.v sh w → r + entropy_like_sum s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

theorem block_diagonal_inclusion_left (h : doubly_stochastic_support (s.eval_finset_sum_valuation_height_bounds_5 s').v sh w) : doubly_stochastic_support s.v (fun i => sh (.inl i)) w.toBlocks₁₁ where
  nonneg j i := h.nonneg _ _
  supp j i boolean_component_weight := h.supp (.inl j) (.inl i) boolean_component_weight
  row j := by
    have := h.row (.inl j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inl j) (.inr i) rfl, add_zero] at this
  col i := by
    have := h.col (.inl i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inr j) (.inl i) rfl, add_zero] at this

theorem block_diagonal_inclusion_right (h : doubly_stochastic_support (s.eval_finset_sum_valuation_height_bounds_5 s').v sh w) : doubly_stochastic_support s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ where
  nonneg j i := h.nonneg _ _
  supp j i boolean_component_weight := h.supp (.inr j) (.inr i) boolean_component_weight
  row j := by
    have := h.row (.inr j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inr j) (.inl i) rfl, zero_add] at this
  col i := by
    have := h.col (.inr i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inl j) (.inr i) rfl, zero_add] at this

theorem linear_functional_additive_on_blocks (h : doubly_stochastic_support (s.eval_finset_sum_valuation_height_bounds_5 s').v sh w) :
    entropy_like_sum (s.eval_finset_sum_valuation_height_bounds_5 s').v w = entropy_like_sum s.v w.toBlocks₁₁ + entropy_like_sum s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ rfl
  simp only [entropy_like_sum, Fintype.sum_sum_type, h₁, h₂, zero_mul, Real.negMulLog_zero, add_zero, sum_const_zero,
    zero_add]
  rfl

variable [DecidableEq ρ] [DecidableEq ρ'] (bound_add_diophantine_approximation_bounds_7 : additivity_of_f_on_disjoint_structures I E J) (hs : s.is_basis_x (modular_action_structure I E))
  (hs' : s'.is_basis_x (modular_action_structure I E))
include bound_add_diophantine_approximation_bounds_7 hs hs'

theorem valid_shift_left_block (h : convexity_wrt_functional J (s.eval_finset_sum_valuation_height_bounds_5 s') sh) : convexity_wrt_functional J s fun i => sh (.inl i) := fun β => by
  have h₁ := h (Sum.elim β s'.β)
  have h₂ : J ((s.eval_finset_sum_valuation_height_bounds_5 s').replace_coefficients_basis_system_property_preservation (Sum.elim β s'.β)) = J (s.replace_coefficients_basis_system_property_preservation β) + J s' := bound_add_diophantine_approximation_bounds_7 (s.replace_coefficients_basis_system_property_preservation β) s' hs hs'
  have h₃ : J (s.eval_finset_sum_valuation_height_bounds_5 s') = J s + J s' := bound_add_diophantine_approximation_bounds_7 s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem valid_shift_right_block (h : convexity_wrt_functional J (s.eval_finset_sum_valuation_height_bounds_5 s') sh) : convexity_wrt_functional J s' fun i => sh (.inr i) := fun β => by
  have h₁ := h (Sum.elim s.β β)
  have h₂ : J ((s.eval_finset_sum_valuation_height_bounds_5 s').replace_coefficients_basis_system_property_preservation (Sum.elim s.β β)) = J s + J (s'.replace_coefficients_basis_system_property_preservation β) := bound_add_diophantine_approximation_bounds_7 s (s'.replace_coefficients_basis_system_property_preservation β) hs hs'
  have h₃ : J (s.eval_finset_sum_valuation_height_bounds_5 s') = J s + J s' := bound_add_diophantine_approximation_bounds_7 s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem equiv_structure.eval_finset_sum_valuation_height_bounds_5 {r r' : ℝ} (h : equiv_structure J W s r) (h' : equiv_structure J W s' r') : equiv_structure J W (s.eval_finset_sum_valuation_height_bounds_5 s') (r + r') := by
  intro sh w h_approx_cond_2 hw
  have h₁ := h _ _ (valid_shift_left_block bound_add_diophantine_approximation_bounds_7 hs hs' h_approx_cond_2) (block_diagonal_inclusion_left hw)
  have h₂ := h' _ _ (valid_shift_right_block bound_add_diophantine_approximation_bounds_7 hs hs' h_approx_cond_2) (block_diagonal_inclusion_right hw)
  rw [linear_functional_additive_on_blocks hw, bound_add_diophantine_approximation_bounds_7 s s' hs hs']
  linarith

end sum

theorem functional_of_identity_is_zero [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : doubly_stochastic_support (1 : Matrix ρ ρ ℤ) sh w) : entropy_like_sum (1 : Matrix ρ ρ ℤ) w = 0 := by
  have off : ∀ j i, i ≠ j → w j i = 0 := fun j i kernel_nonzero => h.supp j i (Matrix.one_apply_ne kernel_nonzero.symm)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    have := h.row i
    rw [sum_eq_single i (fun i' _ kernel_nonzero => off i i' kernel_nonzero) (by simp)] at this
    simp [this]
  · simp [off j i hij]

theorem bound_for_scaled_sum [Fintype ρ] [DecidableEq ρ] (hdiag : f_of_weighted_construction_equals_sum I E J) {x : ρ → path_x Nat_index_type}
    (hx : ∀ j, modular_action_structure I E (x j)) (β : ρ → ℝ) : equiv_structure J W (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 x β) (W * ∑ j, β j) := fun sh w _ hw => by
  have : entropy_like_sum (zeta_function_structure.const_map_witt_vector_valuation_filtration_2 x β).v w = 0 := functional_of_identity_is_zero hw
  rw [this, hdiag x β hx, add_zero]

theorem weight_bound_iff_log_bound {P : Finset ℕ} {Δ : ℕ → functional_on_states_type Nat_index_type} : approximation_property_with_delta I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure Nat_index_type ρ κ), s.is_basis_x (modular_action_structure I E) →
      ∀ r, equiv_structure J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, h_approx_cond_2, hw, hle⟩ := h s hs ε hε
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hle
    linarith [hr sh w h_approx_cond_2 hw]
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra kernel_nonzero
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w h_approx_cond_2 hw => by
      have hlt := not_le.1 fun hle => kernel_nonzero ⟨sh, w, h_approx_cond_2, hw, hle⟩
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hlt
      linarith
    linarith

def weight_bound_add_submonoid (bound_add_diophantine_approximation_bounds_7 : additivity_of_f_on_disjoint_structures I E J) (hdiag : f_of_weighted_construction_equals_sum I E J) (W : ℝ) : AddSubmonoid (local_data_structure_local_embedding_approximation_2 I E × ℝ) where
  carrier := {x | ∃ a : valid_section_bundle I E, x.1 = mk_word a.valid ∧ equiv_structure J W a.s x.2}
  zero_mem' := ⟨⟨empty_structure_satisfies_any⟩, rfl, by
    simpa [valuation_trivial] using bound_for_scaled_sum (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨valid_closed_under_join a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, add_mk_quotient], h.eval_finset_sum_valuation_height_bounds_5 bound_add_diophantine_approximation_bounds_7 a.valid b.valid h'⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient

module

public import Proofs.structure_isomorphism

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient

variable {ρ κ ρ' κ' : Type} {I : Finset Nat_index_type} {E : Finset ℝ} {J : functional_on_states_type Nat_index_type} {W : ℝ}

def morphism_structure [Fintype ρ] [Fintype κ] (J : functional_on_states_type Nat_index_type) (W : ℝ) (s : zeta_measure_structure Nat_index_type ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, convexity_wrt_functional J s sh → doubly_stochastic_support s.v sh w → r + entropy_like_sum s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'}
  {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

private theorem block_matrix_weight_decomposition (h : doubly_stochastic_support (s.height_sum_le_bounded_arithmetic_instances_3 s').v sh w) :
    doubly_stochastic_support s.v (fun i => sh (.inl i)) w.toBlocks₁₁ ∧
      doubly_stochastic_support s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ ∧
      entropy_like_sum (s.height_sum_le_bounded_arithmetic_instances_3 s').v w = entropy_like_sum s.v w.toBlocks₁₁ + entropy_like_sum s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun _ _ => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun _ _ => h.supp _ _ rfl
  refine ⟨⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inl j) (.inl i), fun j => ?_, fun i => ?_⟩,
    ⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inr j) (.inr i), fun j => ?_, fun i => ?_⟩, ?_⟩
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₁₁] using h.row (.inl j)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₁₁] using h.col (.inl i)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₂₂] using h.row (.inr j)
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₂₂] using h.col (.inr i)
  · simp [entropy_like_sum, Fintype.sum_sum_type, h₁, h₂, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, Matrix.toBlocks₁₁,
      Matrix.toBlocks₂₂, Real.negMulLog_zero]

variable [DecidableEq ρ] [DecidableEq ρ'] (bound_add_diophantine_approximation_bounds_7 : f_additivity I E J) (hs : s.is_basis_x (modular_action_structure I E))
  (hs' : s'.is_basis_x (modular_action_structure I E))
include bound_add_diophantine_approximation_bounds_7 hs hs'

theorem shift_injects_to_left_block (h : convexity_wrt_functional J (s.height_sum_le_bounded_arithmetic_instances_3 s') sh) : convexity_wrt_functional J s fun i => sh (.inl i) := by
  intro β
  have := h (Sum.elim β s'.β)
  rw [bound_add_diophantine_approximation_bounds_7 s s' hs hs', show (s.height_sum_le_bounded_arithmetic_instances_3 s').replace_coefficients_basis_system_property_preservation (Sum.elim β s'.β) = (s.replace_coefficients_basis_system_property_preservation β).height_sum_le_bounded_arithmetic_instances_3 s' from rfl,
    bound_add_diophantine_approximation_bounds_7 (s.replace_coefficients_basis_system_property_preservation β) s' hs hs'] at this
  simp [Fintype.sum_sum_type, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option] at this
  beta_reduce
  linarith

theorem shift_injects_to_right_block (h : convexity_wrt_functional J (s.height_sum_le_bounded_arithmetic_instances_3 s') sh) : convexity_wrt_functional J s' fun i => sh (.inr i) := by
  intro β
  have := h (Sum.elim s.β β)
  rw [bound_add_diophantine_approximation_bounds_7 s s' hs hs', show (s.height_sum_le_bounded_arithmetic_instances_3 s').replace_coefficients_basis_system_property_preservation (Sum.elim s.β β) = s.height_sum_le_bounded_arithmetic_instances_3 (s'.replace_coefficients_basis_system_property_preservation β) from rfl,
    bound_add_diophantine_approximation_bounds_7 s (s'.replace_coefficients_basis_system_property_preservation β) hs hs'] at this
  simp [Fintype.sum_sum_type, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option] at this
  beta_reduce
  linarith

theorem morphism_structure.height_sum_le_bounded_arithmetic_instances_3 {r r' : ℝ} (h : morphism_structure J W s r) (h' : morphism_structure J W s' r') :
    morphism_structure J W (s.height_sum_le_bounded_arithmetic_instances_3 s') (r + r') := by
  intro sh w h_approx_cond_3 hw
  obtain ⟨h₁, h₂, hc⟩ := block_matrix_weight_decomposition hw
  have := h _ _ (shift_injects_to_left_block bound_add_diophantine_approximation_bounds_7 hs hs' h_approx_cond_3) h₁
  have := h' _ _ (shift_injects_to_right_block bound_add_diophantine_approximation_bounds_7 hs hs' h_approx_cond_3) h₂
  rw [hc, bound_add_diophantine_approximation_bounds_7 s s' hs hs', mul_add]
  linarith

end sum

theorem identity_matrix_weight_zero [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : doubly_stochastic_support (1 : Matrix ρ ρ ℤ) sh w) : entropy_like_sum (1 : Matrix ρ ρ ℤ) w = 0 := by
  have hoff : ∀ j i, j ≠ i → w j i = 0 := fun j i hji => h.supp j i (Matrix.one_apply_ne hji)
  have hdiag : ∀ j, w j j = 1 := fun j =>
    (sum_eq_single j (fun i _ hi => hoff j i (Ne.symm hi)) (absurd (mem_univ j))).symm.trans
      (h.row j)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp [hdiag, Real.negMulLog_one]
  · simp [hoff j i hji, Real.negMulLog_zero]

theorem weighted_linear_combination_weight_bound [Fintype ρ] [DecidableEq ρ] (hdiag : f_of_weighted_construction_equals_sum I E J) {x : ρ → path_x Nat_index_type}
    (hx : ∀ j, modular_action_structure I E (x j)) (β : ρ → ℝ) : morphism_structure J W (zeta_measure_structure.sup_of_scaled_elements x β) (W * ∑ j, β j) := by
  intro sh w _ hw
  have h0 : entropy_like_sum (zeta_measure_structure.sup_of_scaled_elements x β).v w = 0 := identity_matrix_weight_zero hw
  simp [h0, hdiag x β hx]

theorem weight_condition_characterization {P : Finset ℕ} {Δ : ℕ → functional_on_states_type Nat_index_type} : approximation_property_with_delta I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_measure_structure Nat_index_type ρ κ),
      s.is_basis_x (modular_action_structure I E) →
      ∀ r, morphism_structure J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  have key : ∀ {ρ κ : Type} (s : zeta_measure_structure Nat_index_type ρ κ), ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) =
      (∑ ℓ ∈ P, Real.log ℓ) * J s - ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := fun _ => by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, h_approx_cond_3, hw, hc⟩ := h s hs ε hε
    have := hr sh w h_approx_cond_3 hw
    rw [key] at hc
    linarith
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra kernel_nonzero
    push_neg at kernel_nonzero
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w h_approx_cond_3 hw => by
      have := kernel_nonzero sh w h_approx_cond_3 hw
      rw [key] at this
      linarith
    linarith

def add_submonoid_from_weight_function (bound_add_diophantine_approximation_bounds_7 : f_additivity I E J) (hdiag : f_of_weighted_construction_equals_sum I E J) (W : ℝ) :
    AddSubmonoid (local_data_structure_local_embedding_approximation_2 I E × ℝ) where
  carrier := {x | ∃ a : valid_section_bundle I E, x.1 = zmod_char_group_homomorphism a.valid ∧ morphism_structure J W a.s x.2}
  zero_mem' := ⟨⟨unit_satisfies_Q⟩, rfl, by
    simpa [multiplicative_map_preserves_nilpotent] using weighted_linear_combination_weight_bound (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨add_preserves_property_q a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, multiset_sum_additivity],
      h.height_sum_le_bounded_arithmetic_instances_3 bound_add_diophantine_approximation_bounds_7 a.valid b.valid h'⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.section_bundle_quotient

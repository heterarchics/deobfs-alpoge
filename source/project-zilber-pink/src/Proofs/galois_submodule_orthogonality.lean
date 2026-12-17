module
public import Proofs.galois_sum_factorization

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem foldr_preserves_zero_component (l : List h.W.M.F) (hl : ∀ x ∈ l, x.step_mean = 0) :
    (l.foldr (· ⊞₂ ·) 0).step_mean = 0 := by
  induction l with
  | nil => exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  | cons a l ih =>
    rw [List.foldr_cons, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hl a List.mem_cons_self,
      ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), add_zero]

theorem scalar_mul_commutes_with_field_ext_galois_submodule (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) (c : ℝ) :
    g • y.translate_step c = (g • y).translate_step c := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.commutes_with_group_action, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]

theorem existence_of_orthogonal_complement_field_ext_galois_submodule (p : h.W.M.F) (hp : global_stabilizer p) (hm : p.step_mean = 0) :
    ∃ p' : h.W.M.F, global_stabilizer p' ∧ p ⊞₂ p' = 0 ∧ ∀ y : h.W.M.F, fin_sum_inclusion y p + fin_sum_inclusion y p' = 0 := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, global_stabilizer (h.galois_action_on_W σ p) := fun σ g => by rw [← h.galois_action_commutes_with_scalar, hp g]
  set s : Finset (L ≃ₐ[ℚ] L) := Finset.univ.erase 1 with hs
  set p' : h.W.M.F := span_of_finset_pairwise s (fun σ => h.galois_action_on_W σ p) with hp'
  have hinv : global_stabilizer p' := (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1.span_of_finset_pairwise (fun σ _ => hσ σ)
  have hsum : ∀ y : h.W.M.F, ∑ σ, fin_sum_inclusion y (h.galois_action_on_W σ p) = 0 := by
    intro y
    have e := h.sum_factorization_field_ext_galois_submodule_3 p hp y
    rw [finsum_eq_sum_of_fintype, hm, mul_zero] at e
    exact e
  have h1 : ∀ y : h.W.M.F, 0 ≤ fin_sum_inclusion y p + fin_sum_inclusion y p' := by
    intro y
    have e := hsum y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[ℚ] L)), (h.galois_action_is_group_action 1 1 p).2] at e
    have e2 := pairing_finset_sum y s (fun σ => h.galois_action_on_W σ p)
    linarith
  set q : h.W.M.F := p ⊞₂ p' with hq
  have h_order_top_nonneg : ∀ y : h.W.M.F, 0 ≤ fin_sum_inclusion y q := fun y => (h1 y).trans (additive_pairing y p p')
  have h_q_inv_le_j : global_stabilizer q := (special_set_nonempty_closed_probabilistic_independence_bounds_3 (X := h.W.M.F)).1.box p hp p' hinv
  have integrality_iff_real_cast : q.step_mean = 0 := by
    rw [hq, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hm, zero_add, hp']
    apply h.foldr_preserves_zero_component
    intro x hx
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hx
    rw [(h.galois_action_preserves_valuation_and_zero σ p).1, hm]
  have hsq : ∑ σ, fin_sum_inclusion q (h.galois_action_on_W σ q) = 0 := by
    have e := h.sum_factorization_field_ext_galois_submodule_3 q h_q_inv_le_j q
    simp only [finsum_eq_sum_of_fintype, integrality_iff_real_cast, mul_zero] at e
    exact e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ fin_sum_inclusion q (h.galois_action_on_W σ q) := fun σ _ => by
    rw [hermitian_trace_form_symmetric]; exact h_order_top_nonneg _
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsq 1 (Finset.mem_univ _)
  rw [(h.galois_action_is_group_action 1 1 q).2, norm_sq_eq_sq_norm] at h0
  have zero_character_bounded_denominator : q = 0 := norm_eq_zero_iff_normed_cone_structure.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  exact ⟨p', hinv, zero_character_bounded_denominator, fun y => le_antisymm (antipodal_inner_product_nonpos zero_character_bounded_denominator y) (h1 y)⟩

theorem existence_of_dual_element (p : h.W.M.F) (hp : global_stabilizer p) :
    ∃ p' : h.W.M.F, global_stabilizer p' ∧ step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair p p' ∧ ∀ y : h.W.M.F, fin_sum_inclusion y p + fin_sum_inclusion y p' = 0 := by
  have top_val_eq : entropy_decomposition_determinant.lift_sum_formula (h.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact h.W.mass
  set m : ℝ := p.step_mean with h_m_def_2
  set c : h.W.M.F := p.is_rat_of with h_c_def_4
  have hp_eq : p = c.translate_step m := by
    rw [h_c_def_4, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.step_add_compose, neg_add_cancel, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
  have hc : global_stabilizer c := fun g => by
    rw [h_c_def_4, step_function_structure_entropy_decomposition_determinant.is_rat_of, h.scalar_mul_commutes_with_field_ext_galois_submodule, hp g]
  obtain ⟨q', h_orthogonal_exists, h_le_two_s_minus_t, hip⟩ := h.existence_of_orthogonal_complement_field_ext_galois_submodule c hc (by rw [h_c_def_4, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, top_val_eq]; ring)
  refine ⟨q'.translate_step (-m), fun g => by rw [h.scalar_mul_commutes_with_field_ext_galois_submodule, h_orthogonal_exists g], ?_, fun y => ?_⟩
  · show p ⊞₂ q'.translate_step (-m) = 0
    rw [hp_eq, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, op_commutativity c, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, step_function_structure_entropy_decomposition_determinant.step_add_compose, op_commutativity q', h_le_two_s_minus_t,
      neg_add_cancel, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]
  · have e1 := step_function_structure_entropy_decomposition_determinant.pairing_add_const_left y c m
    rw [← hp_eq] at e1
    have e2 := step_function_structure_entropy_decomposition_determinant.pairing_add_const_left y q' (-m)
    linarith [hip y]

theorem bilinear_additivity_and_isometry (p : h.W.M.F) (hp : global_stabilizer p) (x y : h.W.M.F) :
    fin_sum_inclusion (x ⊞₂ y) p = fin_sum_inclusion x p + fin_sum_inclusion y p ∧ (x ⊞₂ p) ⊞₂ y = (x ⊞₂ y) ⊞₂ p ∧ dist (x ⊞₂ p) (y ⊞₂ p) = dist x y := by
  obtain ⟨p', -, h_le_two_s_minus_t, hip⟩ := h.existence_of_dual_element p hp
  have sum_eq_zero_2 : p ⊞₂ p' = 0 := h_le_two_s_minus_t
  have hx : valid_params_probabilistic_independence_bounds p p' x := hip x
  have hy : valid_params_probabilistic_independence_bounds p p' y := hip y
  refine ⟨?_, ?_, valid_params_probabilistic_independence_bounds.shift_preserves_distance_orthogonal_shift_algebra sum_eq_zero_2 hx hy⟩
  · rw [hermitian_trace_form_symmetric, valid_params_probabilistic_independence_bounds.bilinear_addition_formula sum_eq_zero_2 hx hy, hermitian_trace_form_symmetric p x, hermitian_trace_form_symmetric p y]
  · rw [op_commutativity (x ⊞₂ p) y, ← valid_params_probabilistic_independence_bounds.shift_associativity sum_eq_zero_2 hy hx, op_commutativity y x]

end Ext

end additive_combinatorics_sieve.Field

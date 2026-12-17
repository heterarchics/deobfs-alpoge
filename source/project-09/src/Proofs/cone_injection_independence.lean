module
public import Proofs.alg_indep_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain

open Classical in
private theorem left_component_in_image (X : filtration_data_structure_submodule_filtration_floor_decomposition) {τ : Type} [Fintype τ] (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (j : S.U) (h : ¬∃ k, a k = j.1) : (Sum.inl j.1 : S.γ ⊕ τ) ∈ free_variable_finset X S a := by
  push Not at h
  simp [free_variable_finset, Finset.mem_disjSum, Finset.mem_filter, j.2, h]

private theorem right_component_in_image (X : filtration_data_structure_submodule_filtration_floor_decomposition) {τ : Type} [Fintype τ] (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ)
    (t : τ) (h : (Sum.inr t : Fin X.s ⊕ τ) ∈ S.T) : (Sum.inr t : S.γ ⊕ τ) ∈ free_variable_finset X S a := by
  simp [free_variable_finset, Finset.mem_disjSum, Finset.mem_filter, h]

open Classical in
private def cone_injection_map (X : filtration_data_structure_submodule_filtration_floor_decomposition) {τ : Type} [Fintype τ] (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ)) (a : Fin X.m → S.γ) :
    S.U ⊕ S.T → free_variable_finset X S a ⊕ (Fin X.m ⊕ Fin X.s)
  | .inl j => if h : ∃ k, a k = j.1 then .inr (.inl h.choose) else .inl ⟨.inl j.1, left_component_in_image X S a j h⟩
  | .inr ⟨.inl i, _⟩ => .inr (.inr i)
  | .inr ⟨.inr t, ht⟩ => .inl ⟨.inr t, right_component_in_image X S a t ht⟩

private theorem cone_injection_map_is_injective (X : filtration_data_structure_submodule_filtration_floor_decomposition) {τ : Type} [Fintype τ] (S : galois_descent_data_galois_descent_heights (Fin X.s ⊕ τ))
    (a : Fin X.m → S.γ) : Function.Injective (cone_injection_map X S a) := by
  rintro (j | ⟨i | t, hi⟩) (j' | ⟨i' | t', hi'⟩) he <;> simp only [cone_injection_map] at he
  · by_cases h : ∃ k, a k = j.1 <;> by_cases h' : ∃ k, a k = j'.1 <;> simp only [h, h', dite_true, dite_false,
      reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at he
    · exact congrArg Sum.inl (Subtype.ext (h.choose_spec.symm.trans (he ▸ h'.choose_spec)))
    · exact congrArg Sum.inl (Subtype.ext he)
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h : ∃ k, a k = j.1 <;> simp [h] at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp only [Sum.inr.injEq] at he
    subst he; rfl
  · simp at he
  · by_cases h' : ∃ k, a k = j'.1 <;> simp [h'] at he
  · simp at he
  · simp only [Sum.inl.injEq, Subtype.mk.injEq, Sum.inr.injEq] at he
    subst he; rfl

theorem algebraic_independence_transfer_main_result : algebraic_independence_transfer_algebraic_independence_transfer_2 := by
  intro X g τ _ S a K' _ _ _ x' hX _ _ heq hind
  have hy : AlgebraicIndependent ℚ X.y := hX.indep
  have hsum := AlgebraicIndependent.sumElim_comp hy hind
  have hcomp := hsum.comp (cone_injection_map X S a) (cone_injection_map_is_injective X S a)
  convert hcomp using 1
  funext l
  rcases l with j | ⟨i | t, hi⟩
  · by_cases h : ∃ k, a k = j.1
    · have hnot : Sum.inl j.1 ∉ free_variable_finset X S a := by
        intro hm
        simp only [free_variable_finset, Finset.inl_mem_disjSum, Finset.mem_filter] at hm
        obtain ⟨k, hk⟩ := h
        exact hm.2 k hk
      have h0 := heq _ hnot
      simp only [constraint_polynomial_algebraic_independence_transfer_2, Sum.elim_inl, Sum.elim_inr, h, dite_true, map_sub, aeval_X,
        Function.comp_apply, filtration_data_structure_submodule_filtration_floor_decomposition.y, sub_eq_zero] at h0
      simpa [restrict_to_U_or_T, restrict_to_U, cone_injection_map, h, filtration_data_structure_submodule_filtration_floor_decomposition.y] using h0
    · simp [restrict_to_U_or_T, restrict_to_U, cone_injection_map, h]
  · simp [restrict_to_U_or_T, restrict_to_T, cone_injection_map, filtration_data_structure_submodule_filtration_floor_decomposition.y]
  · simp [restrict_to_U_or_T, restrict_to_T, cone_injection_map]

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2

module
public import Proofs.alg_indep_transfer
public import Proofs.pderiv_substitution_jacobian
public import Proofs.polynomial_genus_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.transcendence_data_diophantine_approximation_framework_2 bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.transcendence_data_diophantine_approximation_framework_2.genus_preservation_and_variable_construction
open Fintype (card)

private theorem val_agrees_with_phi_valuation_filtration_derivatives {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ :=
  dif_pos h

private theorem val_respects_aeval {ι K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (w : ι → K)
    (hw : ∀ i, w i ∈ z.A) (f : MvPolynomial ι ℤ) :
    aeval w f ∈ z.A ∧ z.val (aeval w f) = aeval (z.val ∘ w) f := by
  let w₀ : ι → z.A := fun i => ⟨w i, hw i⟩
  have key : ((aeval w₀ f : z.A) : K) = aeval w f := comp_aeval_apply w₀ z.A.subtype.toIntAlgHom f
  rw [← key]
  refine ⟨(aeval w₀ f).2, ?_⟩
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (aeval w₀ f).2]
  have hφ := comp_aeval_apply w₀ z.φ.toIntAlgHom f
  have boolean_component_weight : (fun i => z.φ.toIntAlgHom (w₀ i)) = z.val ∘ w := funext fun i => (val_agrees_with_phi_valuation_filtration_derivatives z (hw i)).symm
  rw [boolean_component_weight] at hφ
  exact hφ

private theorem val_lifting_compatibility {ι K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (w : ι → K) (t : ι → F)
    (h : ∀ i, w i ∈ z.A ∧ z.val (w i) = t i) : val_in_adjoin w t := by
  intro f hf
  have hz := (val_respects_aeval z w (fun i => (h i).1) f).2
  have h0 : z.val (0 : K) = 0 := by
    rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem]
    exact map_zero z.φ
  have ht : z.val ∘ w = t := funext fun i => (h i).2
  rw [hf, h0, ht] at hz
  exact hz.symm

theorem instance_algebraic_independence_transfer_2 : main_transcendence_implication_algebraic_independence_transfer_2 := by
  classical
  intro etale G hG X g τ _ ω S c a K' _ _ _ x' z' hcard hS h_extra_19 hT ha complex_sign_to_zmod2 hx' heq
  let W : S.γ ⊕ ((Fin X.s ⊕ τ) ⊕ Empty) → K' :=
    Sum.elim (x' ∘ .inl) (Sum.elim (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr)) Empty.elim)
  let t : (Fin X.s ⊕ τ) ⊕ Empty → ℚ := Sum.elim (Sum.elim (X.z.val ∘ X.T) ω) Empty.elim
  have h_tendsto_3 : ∀ i, W i ∈ z'.A ∧ z'.val (W i) = Sum.elim c t i := by
    rintro (j | ((i | s) | k))
    · exact hx' (.inl j)
    · exact complex_sign_to_zmod2 _ (X.mem.2.2 i)
    · exact hx' (.inr s)
    · exact k.elim
  have hH : ∀ j ∉ S.U, aeval (x' ∘ .inl) (S.H j) = 0 := by
    intro j hj
    have h_generic : (Sum.inl j : S.γ ⊕ τ) ∉ free_variable_finset X S a := by simp [free_variable_finset, hj]
    have hna : ¬ ∃ k, a k = j := fun ⟨k, hk⟩ => hj (hk ▸ (ha k).1)
    have h := heq _ h_generic
    simp only [constraint_polynomial_algebraic_independence_transfer_2, Sum.elim_inl, dif_neg hna, if_neg hj, aeval_rename] at h
    exact h
  have hR : ∀ i ∉ S.T,
      aeval (Sum.elim (x' ∘ .inl) (Sum.elim (algebraMap X.K K' ∘ X.T) (x' ∘ .inr))) (S.R i) = 0 := by
    rintro (i | s) hi
    · exact absurd (hT i) hi
    · have h_generic : (Sum.inr s : S.γ ⊕ τ) ∉ free_variable_finset X S a := by simp [free_variable_finset, hi]
      have h := heq _ h_generic
      simp only [constraint_polynomial_algebraic_independence_transfer_2, Sum.elim_inr, if_neg hi, aeval_rename]  at h
      convert h using 3
      funext l
      rcases l with l | i | s <;> rfl
  have hE : jacobian_nondegeneracy_algebraic_independence_bounding S.U S.H (x' ∘ .inl) :=
    etale S.γ K' ℚ S.U S.H (x' ∘ .inl) c (val_lifting_compatibility z' _ _ fun j => hx' (.inl j)) hH h_extra_19.1
  have left_kernel_of_one_minus_eps : jacobian_nondegeneracy_algebraic_independence_bounding (field_variable_set Empty S) (field_variable_rename_map (fun k : Empty => k.elim) S) (Sum.elim c t) :=
    field_jacobian_nonvanishing_implies_transcendence_transcendence_criterion_and_jacobian_2 (Fin X.s ⊕ τ) Empty ℚ (fun k => k.elim) S t c (fun k => k.elim) (by simp) h_extra_19
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i ∉ field_variable_set Empty S, aeval W (field_variable_rename_map (fun k : Empty => k.elim) S i) = 0 := by
    rintro (j | i | k) hi
    · simp only [field_variable_rename_map, Sum.elim_inl, aeval_rename]
      exact hH j fun h => hi (by simp [field_variable_set, h])
    · simp only [field_variable_rename_map, Sum.elim_inr, Sum.elim_inl, aeval_rename]
      convert hR i (fun h => hi (by simp [field_variable_set, h])) using 3
      funext l
      rcases l with l | l <;> rfl
    · exact k.elim
  have h_bound_50 := etale _ K' ℚ (field_variable_set Empty S) (field_variable_rename_map (fun k : Empty => k.elim) S) W (Sum.elim c t)
    (val_lifting_compatibility z' W _ h_tendsto_3) house_zero_eq_zero_house_function_and_theta_polynomials left_kernel_of_one_minus_eps
  have hsize : ∀ i, bounded_dependence_with_constant (G (3 * g)) (restrict_to_U_or_T X S x') (W i) := fun i =>
    property_preserved_under_index_equiv (Equiv.ofBijective _ (sum_elim_to_bijective Empty S)) (by rintro (p | p) <;> rfl)
      (hG (3 * g) _ K' (field_variable_set Empty S) (field_variable_rename_map (fun k : Empty => k.elim) S) W
        (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]; have := hS.1; omega)
        (fun i _ => integrality_degree_monotone_polynomial_homogenization_lift (by omega) (degree_g_preserved_under_construction (fun k => k.elim) hS i)) h_bound_50 i)
  refine ⟨fun j => hG (3 * g) S.γ K' S.U S.H (x' ∘ .inl) (by have := hS.1; omega)
    (fun j _ => integrality_degree_monotone_polynomial_homogenization_lift (by omega) (hS.2.1 j)) hE j, ?_⟩
  rintro (j | s)
  · exact hsize (.inl j)
  · exact hsize (.inr (.inl (.inr s)))

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2

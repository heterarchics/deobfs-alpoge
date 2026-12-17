import Proofs.valuation_intermediate_field
import Proofs.transcendence_basis_fg_2
import Proofs.intermediate_field_adjoin

set_option autoImplicit false
namespace derivation_approximation_framework.derivation_determinant_coefficient_transfer
open IntermediateField GT Set transcendence_basis_module_bounds
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem algebraic_closure_field_adjoin_implication : derivation_approximation_framework.alg_closed_implication := by
  intro _ down r k F L _ _ _ _ _ _ _ _ K _ _ j _ f fr W gt
  let _ : Algebra dual_algebraic_closure_Q k := (IsAlgClosed.lift (R := ℚ) (S := dual_algebraic_closure_Q) (M := k)).toRingHom.toAlgebra
  obtain ⟨s, G, fs, constraint_function, -, identity_germ, polynomial_evaluation_pairing⟩ := wronskian_resultant_transcendence_invariance.reduction_map_lift_addMonoidHom f finite_empty
  obtain ⟨s', g, local_growth_bound_nonsingular_jacobian, fg, -, tg, dg⟩ := wronskian_resultant_transcendence_invariance.reduction_map_lift_addMonoidHom gt.1 finite_empty
  have h_convex_comb_3 : adjoin F (j '' G) = ⊤ := by rw [← adjoin_image_composition, identity_germ, coe_top, image_univ, fr.1]
  choose t amf_construction ht using fun w : W => coeffs_union_of_finset (h_convex_comb_3.ge (mem_top (x := w.1)))
  obtain ⟨S, wrap_function_as_code, a, b⟩ : ∃ S : Set F, S.Finite ∧ s' ⊆ S ∧ ∀ w ∈ g, t w ⊆ S :=
    ⟨s' ∪ ⋃ w ∈ g, t w, local_growth_bound_nonsingular_jacobian.union (fg.biUnion fun w _ => amf_construction w), subset_union_left, fun w m => (subset_biUnion_of_mem (u := t) m).trans subset_union_right⟩
  obtain ⟨M, k₀, hM, f₀, h₀⟩ := finite_set_subfield_intermediate (k := k) dual_algebraic_closure_Q (((fs.image (algebraMap k L)).union (wrap_function_as_code.image (algebraMap F L))).union (constraint_function.image j))
  have := mv_poly_zero_coeff dual_algebraic_closure_Q k₀
  obtain ⟨j', hj⟩ : ∃ j' : adjoin k₀ G →ₐ[k₀] L, ∀ a, j' a = j a := ⟨(j.restrictScalars k₀).comp (adjoin k₀ G).val, fun _ => rfl⟩
  have sc_from_growth : j '' G ⊆ range j' := by
    rintro _ ⟨x, m, rfl⟩
    exact ⟨⟨x, subset_adjoin _ _ m⟩, hj _⟩
  have fr' : independent_pair_structure F j' := ⟨top_unique (h_convex_comb_3.ge.trans (adjoin.mono _ _ _ sc_from_growth)), fr.2.trans (polynomial_evaluation_pairing k₀ fun x m => ⟨⟨x, (h₀ x).2 (hM (.inl (.inl ⟨x, m, rfl⟩)))⟩, rfl⟩)⟩
  have monomial_basis_function : algebraic_elements_in_bottom k₀ (adjoin k₀ S) := adjoin_preserves_property_under_embedding (IsScalarTower.toAlgHom k F L) h₀ fun x m => hM (.inl (.inr ⟨x, m, rfl⟩))
  have unit_inverse_in_group : algebraic_elements_in_bottom k₀ (adjoin k₀ G) := adjoin_preserves_property_under_embedding j h₀ fun x m => hM (.inr ⟨x, m, rfl⟩)
  obtain ⟨C, hC⟩ := intermediate_field_generation_transfer down j' (wronskian_resultant_transcendence_invariance.adjoin_finite_is_fg_wronskian_resultant_transcendence_invariance constraint_function) fr' (adjoin k₀ S) W gt fg tg (dg _ fun x m => ⟨⟨x, subset_adjoin _ _ (a m)⟩, rfl⟩)
    (fun w m => ht w (adjoin (adjoin k₀ S) (range j')).toSubfield
      (fun c n => IntermediateField.algebraMap_mem (adjoin (adjoin k₀ S) (range j')) (⟨c, subset_adjoin _ _ (b w m n)⟩ : adjoin k₀ S)) (sc_from_growth.trans (subset_adjoin _ _)))
    fun L₀ j₀ h => r k₀ (adjoin k₀ S) L₀ (adjoin k₀ G) j₀ f₀ (wronskian_resultant_transcendence_invariance.adjoin_finite_is_fg_wronskian_resultant_transcendence_invariance wrap_function_as_code) monomial_basis_function (wronskian_resultant_transcendence_invariance.adjoin_finite_is_fg_wronskian_resultant_transcendence_invariance constraint_function) unit_inverse_in_group h
  refine ⟨adjoin k (Subtype.val '' (C : Set (adjoin k₀ G))), ?_⟩
  rw [adjoin_image_composition, image_image, hC]
  exact congrArg _ (image_congr fun x _ => hj x)
end derivation_approximation_framework.derivation_determinant_coefficient_transfer

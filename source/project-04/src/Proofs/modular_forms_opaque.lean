import Proofs.bounded_degree_family_2
import Proofs.transcendence_basis_submodule_2
import Proofs.transcendence_basis_submodule

set_option autoImplicit false
set_option linter.all false
namespace transcendence_main_conjectures.transcendence_basis_height_assembly.V
open IntermediateField Set Filter derivation_approximation_framework derivation_approximation_framework.wronskian_resultant_transcendence_invariance transcendence_bounded_freeness.dual_pair_separation.J valuation_derivation_bounds_2.height_polynomial_embedding
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem modular_forms_powers_implies_opaque_proposition (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (pow : derivation_approximation_framework.steinberg_definition) (ultrafilter_limit_property_holds : derivation_approximation_framework.ultrafilter_limit_property) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (transcendence_basis_family_property_weierstrass_approximation_rank_bound : transcendence_main_conjectures.V.transcendence_basis_family_property_bounded_degree_family_properties) : transcendence_main_conjectures.V.base_case_bounded_degree := by
  intro va Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb hD property_transfer_to_module gt
  have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.char_zero_algebraic_extension (k := dual_algebraic_closure_Q)
  have := char_zero_extension dual_algebraic_closure_Q Ω
  have top := va (Fintype.card κ) Ω R (y ∘ (Fintype.equivFin κ).symm) (D ∘ (Fintype.equivFin κ).symm) hD.fg property_transfer_to_module
    (hD.tb.comp_equiv _) (Matrix.ext fun a b => (hD.dual _ _).trans
      ((if_congr (Fintype.equivFin κ).symm.apply_eq_iff_eq rfl rfl).trans Matrix.one_apply.symm)) gt _ le_rfl
  have nm := le_of_le_default (Fintype.card κ)
  have le_E_j : 0 < 2 ^ 2 ^ (Fintype.card κ + 12) := Nat.two_pow_pos _
  generalize 2 ^ 2 ^ (Fintype.card κ + 12) = l at top nm le_E_j
  obtain ⟨g, z, degree_bound_s, hz, poly_size_bound, int_mv_polynomial_eval⟩ := ratio_field_of_valuation_conditions hD.fg hD.tb (cubic_rational_function_identity D l) (eq_top_iff.2 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, gt_degree_membership _ ha, b, gt_degree_membership _ hb, rfl⟩)))) fun sj => pred_intersection_iff.2 fun O o => (comap_uniformizer_surjectivity o.1 sj o.2).elim
  obtain ⟨s, s1, F, ⟨hF, hM⟩, hh⟩ := transcendence_basis_family_property_weierstrass_approximation_rank_bound Ω R τ κ t y D tangent_struct tb hD property_transfer_to_module gt W hW z l le_E_j g degree_bound_s (transcendence_basis_glue tb poly_size_bound) hz
  obtain ⟨r, ψ, h, li, hψ, h0, h1, H⟩ := combined_construction lifted_char_poly_eval pow ultrafilter_limit_property_holds tangent_struct tb hD property_transfer_to_module hW (main_result_assembly_valuation_subring_algebra_extension_invariance Ω R hD.fg κ y D hD _).1 s1 hF hh hM
  refine ⟨_, Nat.succ_pos _, nm, r, ψ, spanning_set_from_cardinality_bound_main li int_mv_polynomial_eval h0 (mul_one h ▸ h1 1 (Or.inl rfl)) fun i => h1 _ (Or.inr ⟨i, rfl⟩), hψ, ?_⟩
  rw [zero_add]
  exact H

end transcendence_main_conjectures.transcendence_basis_height_assembly.V

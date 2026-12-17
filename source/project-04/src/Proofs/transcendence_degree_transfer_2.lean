import Proofs.transcendence_conditions
import Proofs.ramification_degree_bound
import Proofs.computable_common_multiple
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.computable_transcendence_bounds
open IntermediateField GT Set derivation_approximation_framework derivation_approximation_framework.iterated_kernel_field_generation
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem transcendence_degree_transfer_computable_transcendence_bounds_2 (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (descend_2 : derivation_approximation_framework.height_property_simplified_transfer) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Algebra dual_algebraic_closure_Q k] {n m : ℕ} (h : transcendence_main_conjectures.bounded_degree_property_transcendence_main_conjectures n m)
    (property_transfer_to_module : algebraic_elements_in_bottom k K) (t : Algebra.trdeg k K = n) (gt : transcendence_basis_derivation_property k K) : growth_parameters k K m := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_phi_lattice_bound⟩ := transcendence_basis_module_bounds.make_instance dual_algebraic_closure_Q gt.1 property_transfer_to_module
  have := char_zero_extension dual_algebraic_closure_Q k₁
  exact transcendence_main_conjectures.span_power_intermediate_field.ramification_index_transfer_forward lifted_char_poly_eval valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance K₁.val h_phi_lattice_bound fr (h k₁ K₁ f₁ h_phi_lattice_bound (fr.2.symm.trans t) (descend_2 k₁ k K K₁ K₁.val f₂ fr gt))
theorem combined_field_property (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (descend_2 : derivation_approximation_framework.height_property_simplified_transfer) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) : transcendence_main_conjectures.degree_function_implies_uniform_bound := by
  rintro ⟨f, cf, hf⟩
  obtain ⟨c, cc, hc⟩ := iterate_lift_bounded (H := transcendence_main_conjectures.bounded_degree_property_transcendence_main_conjectures) (fun d m j ring_int_embedding h k K _ _ _ _ _ fg property_transfer_to_module t gt => by
    have l := h k K fg property_transfer_to_module t gt
    obtain ⟨σ, _, _, z, D, teichmuller_rep_eval, -⟩ := id l
    exact ((main_result_assembly_valuation_subring_algebra_extension_invariance k K teichmuller_rep_eval.fg σ z D teichmuller_rep_eval m).2.2.2.2.1 l).1 j ring_int_embedding) cf hf
  refine ⟨c, cc, fun n => ⟨(hc n).1, fun k K _ _ _ _ property_transfer_to_module le gt => ?_⟩⟩
  obtain ⟨d, z, -, -, -, tb, -⟩ := gt.2
  have t : Algebra.trdeg k K = d := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin d)
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra dual_algebraic_closure_Q F) := by
    have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : dual_algebraic_closure_Q →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := char_zero_extension k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := to_function.2 k K gt.1 F
  exact transcendence_main_conjectures.span_power_intermediate_field.ramification_index_transfer_backward lifted_char_poly_eval valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance j gt.1 property_transfer_to_module fr (transcendence_degree_transfer_computable_transcendence_bounds_2 lifted_char_poly_eval descend_2 valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance ((hc n).2 d (Nat.cast_le.1 (t.ge.trans le))) (to_function.1 k F L K j gt.1 property_transfer_to_module fr).1 (fr.2.trans t)
    (sub k F L K j gt (ultraproduct_transcendence_basis_valuation_bound.span_finite_generation j fr.1 gt.1) (ultraproduct_transcendence_basis_valuation_bound.algebraic_extension_from_algebraic_generators _ fr.1)))
end transcendence_main_conjectures.computable_transcendence_bounds

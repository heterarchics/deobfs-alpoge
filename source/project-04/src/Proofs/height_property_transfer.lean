import Proofs.valuation_covering_conditions
import Proofs.transcendence_degree_transfer_2
import Proofs.hilbert_irreducibility_bound
import Proofs.ackermann_recursive_bound
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.ackermann_height_bounds.W
open IntermediateField GT Set derivation_approximation_framework derivation_approximation_framework.iterated_kernel_field_generation
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem top (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (descend_2 : derivation_approximation_framework.height_property_simplified_transfer) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (spanning_set_from_cardinality_bound_main : derivation_approximation_framework.spanning_set_from_cardinality_bound) : transcendence_main_conjectures.W.field_transfer_and_trivial_core_implies_main_ackermann_growth_bounds_2 := by
  rintro ⟨f, fb, hf⟩
  obtain ⟨M, M0, bounded_integral_matrix⟩ : ∃ M : ℕ → ℕ, M 0 = 1 ∧ ∀ n, M (n + 1) = f n (M n) * M n :=
    ⟨fun n => Nat.rec 1 (fun n p => f n p * p) n, rfl, fun _ => rfl⟩
  have up : ∀ d m j, 0 < j → transcendence_main_conjectures.bounded_degree_property_transcendence_main_conjectures d m → transcendence_main_conjectures.bounded_degree_property_transcendence_main_conjectures d (j * m) := fun d m j ring_int_embedding h k K _ _ _ _ _ fg property_transfer_to_module t gt => by
    have l := h k K fg property_transfer_to_module t gt
    obtain ⟨σ, _, _, z, D, teichmuller_rep_eval, -⟩ := id l
    exact ((main_result_assembly_valuation_subring_algebra_extension_invariance k K teichmuller_rep_eval.fg σ z D teichmuller_rep_eval m).2.2.2.2.1 l).1 j ring_int_embedding
  have hM : ∀ n, 0 < M n ∧ ∀ d < n, transcendence_main_conjectures.bounded_degree_property_transcendence_main_conjectures d (M n) := fun n => by
    induction n with
    | zero => exact ⟨M0 ▸ one_pos, fun d o => absurd o d.not_lt_zero⟩
    | succ n ih =>
      obtain ⟨pair_zero_eq_encode_decode_state, h⟩ := hf n _ ih.1 ih.2
      rw [bounded_integral_matrix]
      refine ⟨Nat.mul_pos pair_zero_eq_encode_decode_state ih.1, fun d o => ?_⟩
      rcases (Nat.lt_succ_iff.1 o).lt_or_eq with o | rfl
      · exact up d _ _ pair_zero_eq_encode_decode_state (ih.2 d o)
      · rw [mul_comm]
        exact up d _ _ ih.1 h
  intro n m hm k K _ _ _ _ z D property_transfer_to_module gt tb du
  have t : Algebra.trdeg k K = n := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)
  have lv : growth_parameters k K (M (n + 1)) := by
    obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra dual_algebraic_closure_Q F) := by
      have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
      exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
        ⟨(IsAlgClosed.lift : dual_algebraic_closure_Q →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
    have := char_zero_extension k F
    obtain ⟨L, _, _, _, _, j, fr⟩ := to_function.2 k K gt.1 F
    exact transcendence_main_conjectures.span_power_intermediate_field.ramification_index_transfer_backward lifted_char_poly_eval valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance j gt.1 property_transfer_to_module fr (transcendence_main_conjectures.computable_transcendence_bounds.transcendence_degree_transfer_computable_transcendence_bounds_2 lifted_char_poly_eval descend_2 valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance ((hM (n + 1)).2 n n.lt_succ_self) (to_function.1 k F L K j gt.1 property_transfer_to_module fr).1
      (fr.2.trans t) (sub k F L K j gt (ultraproduct_transcendence_basis_valuation_bound.span_finite_generation j fr.1 gt.1) (ultraproduct_transcendence_basis_valuation_bound.algebraic_extension_from_algebraic_generators _ fr.1)))
  have g := transcendence_main_conjectures.span_power_intermediate_field.V_from_conditions lifted_char_poly_eval to_function valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance spanning_set_from_cardinality_bound_main k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ property_transfer_to_module
    (M (n + 1)) (hM (n + 1)).1 lv m (by rw [Fintype.card_fin]; exact (build_step_result fb M0 bounded_integral_matrix n).trans hm)
  refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨x, p, y, q, rfl⟩
  exact ⟨x, y, transcendence_main_conjectures.span_power_intermediate_field.gt_degree_membership (derivation_approximation_framework.pred_intersection_iff.1 p), transcendence_main_conjectures.span_power_intermediate_field.gt_degree_membership (derivation_approximation_framework.pred_intersection_iff.1 q), rfl⟩
end transcendence_main_conjectures.ackermann_height_bounds.W

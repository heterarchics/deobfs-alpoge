import Proofs.derivation_filtration
import Proofs.valuation_height_derivations
import Proofs.fixed_field_transcendence
import Proofs.intermediate_field_existence_2
import Proofs.field_extension_generation

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.iterated_kernel_field_generation
open IntermediateField GT Set
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
variable {k F K L σ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [Fintype σ] [DecidableEq σ]

variable (k K) in
def generic_point_structure (w : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), tangent_space_structure (k := k) z D ∧ quotients_generate_top k (cubic_rational_function_identity D w : Set K)

theorem mem_iterated_kernel_iff {D : σ → Derivation k K K} {m : ℕ} {g : K} : g ∈ cubic_rational_function_identity D m ↔ full_diophantine_data D m (fun _ => 1) g := by simp only [cubic_rational_function_identity, pred_intersection_iff]

variable [CharZero k]

theorem iterated_kernel_is_subring (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) {w : ℕ} (h : generic_point_structure k K w) {z : σ → K} {D : σ → Derivation k K K} (teichmuller_rep_eval : tangent_space_structure z D) : quotients_generate_top k (cubic_rational_function_identity D w : Set K) := by
  obtain ⟨σ', _, _, z', D', h_tangent_struct, a⟩ := h
  obtain ⟨c, c0, hc⟩ := (main_result_assembly_valuation_subring_algebra_extension_invariance k K teichmuller_rep_eval.fg σ' z' D' h_tangent_struct w).2.2.1 σ z D teichmuller_rep_eval
  exact trivial_map_with_valuation (pow_ne_zero w c0) (fun g p => (hc w g).1 p) a

theorem pair_def (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (spanning_set_from_cardinality_bound_main : derivation_approximation_framework.spanning_set_from_cardinality_bound) [Algebra dual_algebraic_closure_Q k] (f : field_extension_finitely_generated dual_algebraic_closure_Q k) {n m w : ℕ} (m0 : 0 < m) (t : Algebra.trdeg k K = n)
    (h : growth_parameters k K m) (hw : (n + 1) * m + 1 + m + m * ((n + 1) * m + 1) ≤ w) : generic_point_structure k K w := by
  obtain ⟨σ, _, _, z, D, teichmuller_rep_eval, g, degree_bound_s, hg⟩ := h
  have c : Fintype.card σ = n := by
    have e := teichmuller_rep_eval.tb.cardinalMk_eq_trdeg.trans t
    rw [Cardinal.mk_fintype] at e
    exact_mod_cast e
  have sp := spanning_set_from_cardinality_bound_main k K teichmuller_rep_eval.fg σ z D teichmuller_rep_eval f m g degree_bound_s hg
  rw [c] at sp
  exact ⟨σ, _, _, z, D, teichmuller_rep_eval, cubic_growth_dominance (cubic_rational_function_identity D) (mem_iterated_kernel_iff.2 fun O _ => pred_zero_iff.2 (map_one _).le)
    (fun a => (main_result_assembly_valuation_subring_algebra_extension_invariance k K teichmuller_rep_eval.fg σ z D teichmuller_rep_eval a).2.1) z m0 degree_bound_s
    (mem_iterated_kernel_iff.2 fun O o => (hg O o).mono ((inv_le_one₀ (height_pos_derivation_approximation_framework z O)).2 (height_one_le_derivation_approximation_framework z O)))
    (fun i => mem_iterated_kernel_iff.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (height_pos_derivation_approximation_framework z O)).2 ((valuation_le_height z O i).trans_eq (one_mul _).symm))) sp hw⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem trace_and_rank_formula (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (j : K →ₐ[k] L) (f : field_extension_finitely_generated k K) (property_transfer_to_module : algebraic_elements_in_bottom k K)
    (fr : independent_pair_structure F j) (w : ℕ) : generic_point_structure k K w ↔ generic_point_structure F L w := by
  classical
  have := char_zero_extension k F
  obtain ⟨σ, _, z, tb⟩ := nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer f
  have := Fintype.ofFinite σ
  have h_teichmuller_rep : IsTranscendenceBasis F (j ∘ z) :=
    (nonvanishing_rank_stop.algebraic_independent_composed_transcendence j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (nonvanishing_rank_stop.algebraic_identity_TEPQ j tb fr.1)
  obtain ⟨D, teichmuller_rep_eval, -⟩ := (lifted_char_poly_eval k K f σ z tb).1
  obtain ⟨D', h_tangent_struct, -⟩ := (lifted_char_poly_eval F L (ultraproduct_transcendence_basis_valuation_bound.span_finite_generation j fr.1 f) σ _ h_teichmuller_rep).1
  have e := valuation_ring_derivation_main_theorem k F L K j property_transfer_to_module fr σ z D D' w teichmuller_rep_eval h_tangent_struct
  refine ⟨fun h => ⟨σ, inferInstance, inferInstance, _, D', h_tangent_struct, ?_⟩,
    fun h => ⟨σ, inferInstance, inferInstance, z, D, teichmuller_rep_eval, val_tendsto_inf j (to_function.1 k F L K j f property_transfer_to_module fr).2.1 ?_⟩⟩
  · rw [e]
    exact up j fr.1 (iterated_kernel_is_subring main_result_assembly_valuation_subring_algebra_extension_invariance h teichmuller_rep_eval)
  · rw [← e]
    exact iterated_kernel_is_subring main_result_assembly_valuation_subring_algebra_extension_invariance h h_tangent_struct

theorem mid (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (descend_2 : derivation_approximation_framework.height_property_simplified_transfer) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) [Algebra dual_algebraic_closure_Q k] {n w : ℕ}
    (h : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → algebraic_elements_in_bottom k K →
      Algebra.trdeg k K = n → transcendence_basis_derivation_property k K → generic_point_structure k K w) (property_transfer_to_module : algebraic_elements_in_bottom k K) (t : Algebra.trdeg k K = n)
    (gt : transcendence_basis_derivation_property k K) : generic_point_structure k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_phi_lattice_bound⟩ := transcendence_basis_module_bounds.make_instance dual_algebraic_closure_Q gt.1 property_transfer_to_module
  have := char_zero_extension dual_algebraic_closure_Q k₁
  exact (trace_and_rank_formula lifted_char_poly_eval to_function valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance K₁.val f₂ h_phi_lattice_bound fr w).1 (h k₁ K₁ f₁ h_phi_lattice_bound (fr.2.symm.trans t) (descend_2 k₁ k K K₁ K₁.val f₂ fr gt))

theorem main_conjunction_third_group_holds : derivation_approximation_framework.main_conjunction_third_group := by
  intro lifted_char_poly_eval sub descend_2 to_function _ valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance _ spanning_set_from_cardinality_bound_main hm0 n
  obtain ⟨m, m0, hm⟩ := hm0 n
  refine ⟨(n + 1) * m + 1 + m + m * ((n + 1) * m + 1), fun w hw k K _ _ _ _ z D property_transfer_to_module gt tb du => ?_⟩
  have teichmuller_rep_eval : tangent_space_structure z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra dual_algebraic_closure_Q F) := by
    have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : dual_algebraic_closure_Q →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := char_zero_extension k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := to_function.2 k K gt.1 F
  have g := iterated_kernel_is_subring main_result_assembly_valuation_subring_algebra_extension_invariance ((trace_and_rank_formula lifted_char_poly_eval to_function valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance j gt.1 property_transfer_to_module fr w).2 (mid lifted_char_poly_eval descend_2 to_function valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance (n := n)
    (fun k K _ _ _ _ _ f property_transfer_to_module t gt => pair_def main_result_assembly_valuation_subring_algebra_extension_invariance spanning_set_from_cardinality_bound_main f m0 t (hm k K f property_transfer_to_module t gt) hw) (to_function.1 k F L K j gt.1 property_transfer_to_module fr).1
    (fr.2.trans (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)))
    (sub k F L K j gt (ultraproduct_transcendence_basis_valuation_bound.span_finite_generation j fr.1 gt.1) (ultraproduct_transcendence_basis_valuation_bound.algebraic_extension_from_algebraic_generators _ fr.1)))) teichmuller_rep_eval
  have rr : ∀ g, g ∈ cubic_rational_function_identity D w → integrality_condition_valuation_transcendence D w g := fun g h => (ultraproduct_transcendence_basis_valuation_bound.derivation_order_iff_valuation_bound D w g).2 fun O o =>
    (mem_iterated_kernel_iff.1 h O o).imp fun _ hu => ⟨hu.1, hu.2.trans_eq (one_mul _)⟩
  refine top_unique (g.ge.trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨a, p, b, q, rfl⟩
  exact ⟨a, b, rr a p, rr b q, rfl⟩

end derivation_approximation_framework.iterated_kernel_field_generation

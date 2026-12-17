import Proofs.derivation_filtration
import Proofs.valuation_height_derivations
import Proofs.fixed_field_transcendence
import Proofs.intermediate_field_existence
import Proofs.field_extension_generation

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.iterated_kernel_field_generation
open IntermediateField GT Set
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
variable {k F K L σ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [Fintype σ] [DecidableEq σ]

variable (k K) in
def generic_point_structure (w : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), tangent_space_structure (k := k) z D ∧ quotients_generate_top k (quadratic_fourier_condition D w : Set K)

theorem mem_iterated_kernel_iff {D : σ → Derivation k K K} {m : ℕ} {g : K} : g ∈ quadratic_fourier_condition D m ↔ full_data_transcendence_bounded_freeness D m (fun _ => 1) g := by simp only [quadratic_fourier_condition, pred_intersection_iff]

variable [CharZero k]

theorem reindex_valuation (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) {w : ℕ} (h : generic_point_structure k K w) {z : σ → K} {D : σ → Derivation k K K} (G_composition : tangent_space_structure z D) : quotients_generate_top k (quadratic_fourier_condition D w : Set K) := by
  obtain ⟨σ', _, _, z', D', h_tangent_struct, a⟩ := h
  obtain ⟨c, c0, hc⟩ := (main_result_assembly_valuation_subring_algebra_extension_invariance k K G_composition.fg σ' z' D' h_tangent_struct w).2.2.1 σ z D G_composition
  exact gl_one_section_exists (pow_ne_zero w c0) (fun g p => (hc w g).1 p) a

theorem lift_to_extended_index (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (rational_point_extension : derivation_approximation_framework.good_triple_properties) [Algebra dual_algebraic_closure_Q k] (f : field_extension_finitely_generated dual_algebraic_closure_Q k) {n m w : ℕ} (m0 : 0 < m) (t : Algebra.trdeg k K = n)
    (h : growth_parameters k K m) (hw : (n + 1) * m + 1 + m + m * ((n + 1) * m + 1) ≤ w) : generic_point_structure k K w := by
  obtain ⟨σ, _, _, z, D, G_composition, g, g_at_base, hg⟩ := h
  have c : Fintype.card σ = n := by
    have e := G_composition.tb.cardinalMk_eq_trdeg.trans t
    rw [Cardinal.mk_fintype] at e
    exact_mod_cast e
  have sp := rational_point_extension k K G_composition.fg σ z D G_composition f m g g_at_base hg
  rw [c] at sp
  exact ⟨σ, _, _, z, D, G_composition, cubic_growth_dominance (quadratic_fourier_condition D) (mem_iterated_kernel_iff.2 fun O _ => pred_zero_iff.2 (map_one _).le)
    (fun a => (main_result_assembly_valuation_subring_algebra_extension_invariance k K G_composition.fg σ z D G_composition a).2.1) z m0 g_at_base
    (mem_iterated_kernel_iff.2 fun O o => (hg O o).mono ((inv_le_one₀ (height_pos_derivation_approximation_framework z O)).2 (height_one_le_derivation_approximation_framework z O)))
    (fun i => mem_iterated_kernel_iff.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (height_pos_derivation_approximation_framework z O)).2 ((valuation_le_height z O i).trans_eq (one_mul _).symm))) sp hw⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem sqrt_eight_lambda_eta (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (to_function : derivation_approximation_framework.main_height_theorem_statement) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (j : K →ₐ[k] L) (f : field_extension_finitely_generated k K) (holds_commutation_under_algebra_map : algebraic_elements_in_bottom k K)
    (fr : independent_pair_structure F j) (w : ℕ) : generic_point_structure k K w ↔ generic_point_structure F L w := by
  classical
  have := mv_poly_zero_coeff k F
  obtain ⟨σ, _, z, tb⟩ := nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer f
  have := Fintype.ofFinite σ
  have h_teichmuller_rep : IsTranscendenceBasis F (j ∘ z) :=
    (nonvanishing_rank_stop.approximation_implies_relation j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (nonvanishing_rank_stop.adjoin_algebraic_of_algebraically_independent j tb fr.1)
  obtain ⟨D, G_composition, -⟩ := (main_result_6_2 k K f σ z tb).1
  obtain ⟨D', h_tangent_struct, -⟩ := (main_result_6_2 F L (ultraproduct_transcendence_basis_valuation_bound.span_finite_generation j fr.1 f) σ _ h_teichmuller_rep).1
  have e := valuation_ring_derivation_main_theorem k F L K j holds_commutation_under_algebra_map fr σ z D D' w G_composition h_tangent_struct
  refine ⟨fun h => ⟨σ, inferInstance, inferInstance, _, D', h_tangent_struct, ?_⟩,
    fun h => ⟨σ, inferInstance, inferInstance, z, D, G_composition, alg_indep_elim j (to_function.1 k F L K j f holds_commutation_under_algebra_map fr).2.1 ?_⟩⟩
  · rw [e]
    exact up j fr.1 (reindex_valuation main_result_assembly_valuation_subring_algebra_extension_invariance h G_composition)
  · rw [← e]
    exact reindex_valuation main_result_assembly_valuation_subring_algebra_extension_invariance h h_tangent_struct

theorem mid (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (eval_composed_with_w_nonzero : derivation_approximation_framework.approximation_descent) (to_function : derivation_approximation_framework.main_height_theorem_statement) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) [Algebra dual_algebraic_closure_Q k] {n w : ℕ}
    (h : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → algebraic_elements_in_bottom k K →
      Algebra.trdeg k K = n → transcendence_basis_derivation_property k K → generic_point_structure k K w) (holds_commutation_under_algebra_map : algebraic_elements_in_bottom k K) (t : Algebra.trdeg k K = n)
    (gt : transcendence_basis_derivation_property k K) : generic_point_structure k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_phi_lattice_bound⟩ := transcendence_basis_module_bounds.make_instance dual_algebraic_closure_Q gt.1 holds_commutation_under_algebra_map
  have := mv_poly_zero_coeff dual_algebraic_closure_Q k₁
  exact (sqrt_eight_lambda_eta main_result_6_2 to_function valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance K₁.val f₂ h_phi_lattice_bound fr w).1 (h k₁ K₁ f₁ h_phi_lattice_bound (fr.2.symm.trans t) (eval_composed_with_w_nonzero k₁ k K K₁ K₁.val f₂ fr gt))

theorem main_conjunction_third_group_holds : derivation_approximation_framework.main_conjunction_third_group := by
  intro main_result_6_2 sub eval_composed_with_w_nonzero to_function _ valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance _ rational_point_extension hm0 n
  obtain ⟨m, m0, hm⟩ := hm0 n
  refine ⟨(n + 1) * m + 1 + m + m * ((n + 1) * m + 1), fun w hw k K _ _ _ _ z D holds_commutation_under_algebra_map gt tb du => ?_⟩
  have G_composition : tangent_space_structure z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra dual_algebraic_closure_Q F) := by
    have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : dual_algebraic_closure_Q →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := mv_poly_zero_coeff k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := to_function.2 k K gt.1 F
  have g := reindex_valuation main_result_assembly_valuation_subring_algebra_extension_invariance ((sqrt_eight_lambda_eta main_result_6_2 to_function valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance j gt.1 holds_commutation_under_algebra_map fr w).2 (mid main_result_6_2 eval_composed_with_w_nonzero to_function valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance (n := n)
    (fun k K _ _ _ _ _ f holds_commutation_under_algebra_map t gt => lift_to_extended_index main_result_assembly_valuation_subring_algebra_extension_invariance rational_point_extension f m0 t (hm k K f holds_commutation_under_algebra_map t gt) hw) (to_function.1 k F L K j gt.1 holds_commutation_under_algebra_map fr).1
    (fr.2.trans (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)))
    (sub k F L K j gt (ultraproduct_transcendence_basis_valuation_bound.span_finite_generation j fr.1 gt.1) (ultraproduct_transcendence_basis_valuation_bound.algebraic_extension_from_algebraic_generators _ fr.1)))) G_composition
  have rr : ∀ g, g ∈ quadratic_fourier_condition D w → analytic_extension_into_cone D w g := fun g h => (ultraproduct_transcendence_basis_valuation_bound.injective_fderiv_iff D w g).2 fun O o =>
    (mem_iterated_kernel_iff.1 h O o).imp fun _ hu => ⟨hu.1, hu.2.trans_eq (one_mul _)⟩
  refine top_unique (g.ge.trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨a, p, b, q, rfl⟩
  exact ⟨a, b, rr a p, rr b q, rfl⟩

end derivation_approximation_framework.iterated_kernel_field_generation

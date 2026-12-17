import Proofs.bounded_degree_composition
import Proofs.iterated_kernel_transcendence
import Proofs.intermediate_field_alg
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.span_power_intermediate_field
open IntermediateField GT Set derivation_approximation_framework derivation_approximation_framework.iterated_kernel_field_generation
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [CharZero k]
section
variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] {m : ℕ}

theorem ramification_index_transfer_forward (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (j : K →ₐ[k] L) (holds_commutation_under_algebra_map : algebraic_elements_in_bottom k K) (fr : derivation_approximation_framework.independent_pair_structure F j) (h : growth_parameters k K m) : growth_parameters F L m := by
  have := mv_poly_zero_coeff k F
  obtain ⟨σ, _, _, z, D, G_composition, g, g_at_base, hg⟩ := h
  have h_teichmuller_rep : IsTranscendenceBasis F (j ∘ z) :=
    (nonvanishing_rank_stop.approximation_implies_relation j G_composition.tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (nonvanishing_rank_stop.adjoin_algebraic_of_algebraically_independent j G_composition.tb fr.1)
  obtain ⟨D', h_tangent_struct, -⟩ := (main_result_6_2 F L (ultraproduct_transcendence_basis_valuation_bound.span_finite_generation j fr.1 G_composition.fg) σ _ h_teichmuller_rep).1
  have r : ∀ a ∈ quadratic_fourier_condition D m, j a ∈ quadratic_fourier_condition D' m := fun a ha => (valuation_ring_derivation_main_theorem k F L K j holds_commutation_under_algebra_map fr σ z D D' m G_composition h_tangent_struct).ge (Submodule.subset_span ⟨a, ha, rfl⟩)
  have a1 := r g (mem_iterated_kernel_iff.2 fun O o => (hg O o).mono ((inv_le_one₀ (height_pos_derivation_approximation_framework z O)).2 (height_one_le_derivation_approximation_framework z O)))
  have a2 := fun i => r (z i * g) (mem_iterated_kernel_iff.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (height_pos_derivation_approximation_framework z O)).2 ((valuation_le_height z O i).trans_eq (one_mul _).symm)))
  have ring_int_embedding : j g ≠ 0 := (map_ne_zero j).2 g_at_base
  refine (main_result_assembly_valuation_subring_algebra_extension_invariance F L h_tangent_struct.fg σ _ D' h_tangent_struct m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, a1, ring_int_embedding⟩,
    is_algebraic_of_le_transitive (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, a2 i, _, a1, ?_⟩)) h_teichmuller_rep.isAlgebraic_field⟩
  rw [map_mul, mul_div_cancel_right₀ _ ring_int_embedding]
  rfl

theorem ramification_index_transfer_backward (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (j : K →ₐ[k] L) (f : field_extension_finitely_generated k K) (holds_commutation_under_algebra_map : algebraic_elements_in_bottom k K) (fr : derivation_approximation_framework.independent_pair_structure F j) (h : growth_parameters F L m) : growth_parameters k K m := by
  classical
  have := mv_poly_zero_coeff k F
  obtain ⟨σ, _, z, tb⟩ := nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer f
  have := Fintype.ofFinite σ
  have h_teichmuller_rep : IsTranscendenceBasis F (j ∘ z) :=
    (nonvanishing_rank_stop.approximation_implies_relation j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (nonvanishing_rank_stop.adjoin_algebraic_of_algebraically_independent j tb fr.1)
  obtain ⟨D, G_composition, -⟩ := (main_result_6_2 k K f σ z tb).1
  obtain ⟨D', h_tangent_struct, -⟩ := (main_result_6_2 F L (ultraproduct_transcendence_basis_valuation_bound.span_finite_generation j fr.1 f) σ _ h_teichmuller_rep).1
  have e := valuation_ring_derivation_main_theorem k F L K j holds_commutation_under_algebra_map fr σ z D D' m G_composition h_tangent_struct
  obtain ⟨n0, al⟩ := (main_result_assembly_valuation_subring_algebra_extension_invariance F L h_tangent_struct.fg σ _ D' h_tangent_struct m).2.2.2.1.1 h
  have n1 : quadratic_fourier_condition D m ≠ ⊥ := fun b => n0 (by rw [e, b]; simp)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 n1
  refine (main_result_assembly_valuation_subring_algebra_extension_invariance k K f σ z D G_composition m).2.2.2.1.2 ⟨n1, intermediate_field_algebraic_from_trdeg (F := F) j _ (is_algebraic_of_le_transitive (adjoin_le_iff.2 ?_) al)
    (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ)) fr.2⟩
  have q : ∀ y ∈ quadratic_fourier_condition D' m, y / j u ∈ adjoin F (range (j.comp (adjoin k {a | ∃ g ∈ quadratic_fourier_condition D m, ∃ g' ∈ quadratic_fourier_condition D m, a = g / g'}).val)) := fun y hy =>
    isomorphic_extension_criterion _ (fun c => IntermediateField.algebraMap_mem _ c) (by
      rintro _ ⟨a, ha, rfl⟩
      exact subset_adjoin _ _ (mem_range.2 ⟨⟨a / u, subset_adjoin _ _ (mem_setOf.2 ⟨a, ha, u, hu, rfl⟩)⟩, map_div₀ j a u⟩)) (e.le hy)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [← div_div_div_cancel_right₀ ((map_ne_zero j).2 u0) a b]
  exact div_mem (q a ha) (q b hb)
end

theorem ramification_degree_bound (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (to_function : derivation_approximation_framework.main_height_theorem_statement) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (rational_point_extension : derivation_approximation_framework.good_triple_properties) [Algebra dual_algebraic_closure_Q k] {n m w : ℕ} (f : field_extension_finitely_generated k K) (holds_commutation_under_algebra_map : algebraic_elements_in_bottom k K)
    (t : Algebra.trdeg k K = n) (m0 : 0 < m) (h : growth_parameters k K m) (hw : (n + 2) * (m + 1) ^ 2 ≤ w) : generic_point_structure k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_phi_lattice_bound⟩ := transcendence_basis_module_bounds.make_instance dual_algebraic_closure_Q f holds_commutation_under_algebra_map
  have := mv_poly_zero_coeff dual_algebraic_closure_Q k₁
  exact (sqrt_eight_lambda_eta main_result_6_2 to_function valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance K₁.val f₂ h_phi_lattice_bound fr w).1 (lift_to_extended_index main_result_assembly_valuation_subring_algebra_extension_invariance rational_point_extension f₁ m0 (fr.2.symm.trans t) (ramification_index_transfer_backward main_result_6_2 valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance K₁.val f₂ h_phi_lattice_bound fr h)
    ((Nat.le.intro (k := m * m + n * m + n + m + 1) (by ring)).trans hw))

theorem commutator_span (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (to_function : derivation_approximation_framework.main_height_theorem_statement) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (rational_point_extension : derivation_approximation_framework.good_triple_properties) : transcendence_main_conjectures.hilbert_irreducibility_degree_bound_transcendence_main_conjectures := by
  intro k K _ _ _ _ fg σ _ _ z D G_composition holds_commutation_under_algebra_map m m0 lv w hw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra dual_algebraic_closure_Q F) := by
    have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : dual_algebraic_closure_Q →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := mv_poly_zero_coeff k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := to_function.2 k K fg F
  exact reindex_valuation main_result_assembly_valuation_subring_algebra_extension_invariance ((sqrt_eight_lambda_eta main_result_6_2 to_function valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance j fg holds_commutation_under_algebra_map fr w).2 (ramification_degree_bound main_result_6_2 to_function valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance rational_point_extension (ultraproduct_transcendence_basis_valuation_bound.span_finite_generation j fr.1 fg) (to_function.1 k F L K j fg holds_commutation_under_algebra_map fr).1
    (fr.2.trans (G_composition.tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ))) m0 (ramification_index_transfer_forward main_result_6_2 valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance j holds_commutation_under_algebra_map fr lv) hw)) G_composition
end transcendence_main_conjectures.span_power_intermediate_field

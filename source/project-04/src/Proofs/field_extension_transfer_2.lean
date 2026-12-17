import Proofs.spanning_set_filtration
import Proofs.transcendence_basis_transfer_2
import Proofs.dirichlet_span_products
import Proofs.residue_ring_hom_props
import Proofs.char_zero_valuation_subring

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.valuation_subring_weighted_homogeneous_transfer
open Filter Submodule Set dirichlet_finite_generation_span_products
open transcendence_bounded_freeness.dual_pair_separation (approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass map_stab)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem finitely_generated_over_Q_transfer {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (h : field_extension_finitely_generated dual_algebraic_closure_Q K) : good_ring dual_algebraic_closure_Q K :=
  have := char_zero_extension dual_algebraic_closure_Q K
  ⟨h, gt_degree_membership⟩

theorem implication_chain_three_holds_valuation_subring_weighted_homogeneous_transfer : derivation_approximation_framework.implication_chain_three_derivation_approximation_framework := by
  intro pow bound_span Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb teichmuller_rep_eval property_transfer_to_module gt
  obtain ⟨W, hW⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.char_zero_algebraic_extension (k := dual_algebraic_closure_Q)
  obtain ⟨m, m1, c, l, b, E, V, F, perm_invariant_family_pointwise, schwarz_lemma_monotonicity, bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo, -, kernel_induced_distance, hF, h⟩ := bound_span Ω R τ κ t y D tangent_struct tb teichmuller_rep_eval property_transfer_to_module gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := basis_repr_decomposition perm_invariant_family_pointwise
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => kernel_induced_distance _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, quadratic_form_expr, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := finitely_generated_over_Q_transfer tangent_struct
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R teichmuller_rep_eval.fg property_transfer_to_module L (Fin n) ι hι
  have r2 : good_ring dual_algebraic_closure_Q R := finitely_generated_over_Q_transfer (tangent_struct.trans teichmuller_rep_eval.fg)
  have real_inequality_convexity : good_ring dual_algebraic_closure_Q L := finitely_generated_over_Q_transfer (tangent_struct.trans fL)
  obtain ⟨e, exponential_bound_k_bounded_field_degree_framework, e0⟩ := (Submodule.ne_bot_iff E).1 schwarz_lemma_monotonicity
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨large_exponent_constant, -, unit_shift_lemma, pair_four_eq_neg⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance W hW Ω L
    have fr : ∃ᶠ p in approximation_transfer_3, p % m = 1 := dirichlet_theorem m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, two_pow_le_ack_three, pow_four_le_two_pow, primrec2_const_second, hecke_Hv_satisfies_condition⟩ := (fr.and_eventually (large_exponent_constant.and ((unit_shift_lemma _ (finite_singleton (∏ i, ι i e))).and
      ((pair_four_eq_neg _ _ (fg_span (finite_singleton (∏ i, ι i e))) (span_finite_generation quadratic_form_expr)).1.and ((hW.mem R e).and ev))))).exists
    refine pow_four_le_two_pow.2.2 ?_ (mem_span_singleton_self _)
    rw [two_pow_le_ack_three.1, image_singleton, span_singleton_le_iff_mem]
    have := hecke_Hv_satisfies_condition p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 exponential_bound_k_bounded_field_degree_framework primrec2_const_second, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, ceil_ratio_k, rfl⟩
    exact ⟨g, subset_span ceil_ratio_k, rfl⟩
  obtain ⟨a, rescaled_y_flow, a0⟩ := def_reindex_slice ψ ι (ind _ ψ li) (bounded_degree_exponent_type_polynomial_vanishing_cardinality_bo exponential_bound_k_bounded_field_degree_framework) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ rescaled_y_flow).1, a0⟩

end derivation_approximation_framework.valuation_subring_weighted_homogeneous_transfer

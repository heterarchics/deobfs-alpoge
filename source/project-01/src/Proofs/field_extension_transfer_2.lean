import Proofs.spanning_set_filtration
import Proofs.transcendence_basis_transfer_3
import Proofs.dirichlet_span_products
import Proofs.residue_ring_hom_props
import Proofs.char_zero_valuation_subring

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.valuation_subring_weighted_homogeneous_transfer
open Filter Submodule Set dirichlet_finite_generation_span_products
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent (approximation_transfer_3 lattice_structure real_span_lie CompatibleResidueMapClass d_minus)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring unit_congruence_pair GoodValuationFamily)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem finitely_generated_over_Q_transfer {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (h : field_extension_finitely_generated dual_algebraic_closure_Q K) : good_ring dual_algebraic_closure_Q K :=
  have := mv_poly_zero_coeff dual_algebraic_closure_Q K
  ⟨h, algebraic_elements_are_base⟩

theorem implication_chain_three_holds_valuation_subring_weighted_homogeneous_transfer : derivation_approximation_framework.implication_chain_three_derivation_approximation_framework := by
  intro pow bound_span Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb G_composition holds_commutation_under_algebra_map gt
  obtain ⟨W, hW⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.computable_int_mod (k := dual_algebraic_closure_Q)
  obtain ⟨m, m1, c, l, b, E, V, F, perm_invariant_family_pointwise, mu_prime_at_base, height_estimates, -, gt_implies_trivial_gt, hF, h⟩ := bound_span Ω R τ κ t y D tangent_struct tb G_composition holds_commutation_under_algebra_map gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := basis_repr_decomposition perm_invariant_family_pointwise
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => gt_implies_trivial_gt _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, quadratic_form_expr, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := finitely_generated_over_Q_transfer tangent_struct
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R G_composition.fg holds_commutation_under_algebra_map L (Fin n) ι hι
  have r2 : good_ring dual_algebraic_closure_Q R := finitely_generated_over_Q_transfer (tangent_struct.trans G_composition.fg)
  have real_inequality_convexity : good_ring dual_algebraic_closure_Q L := finitely_generated_over_Q_transfer (tangent_struct.trans fL)
  obtain ⟨e, exponential_bound_k_bounded_field_degree_framework, e0⟩ := (Submodule.ne_bot_iff E).1 mu_prime_at_base
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨nat_index_eq, -, pair_three_eq_mul, pair_four_eq_neg⟩ := transcendence_bounded_freeness.char_zero_reduction_valuation.full_closure_structure_instance W hW Ω L
    have fr : ∃ᶠ p in approximation_transfer_3, p % m = 1 := dirichlet_theorem m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, main_composite_result_height_bounds, primrec2_pair_fst, primrec2_const_second, hecke_Hv_satisfies_condition⟩ := (fr.and_eventually (nat_index_eq.and ((pair_three_eq_mul _ (finite_singleton (∏ i, ι i e))).and
      ((pair_four_eq_neg _ _ (fg_span (finite_singleton (∏ i, ι i e))) (span_finite_generation quadratic_form_expr)).1.and ((hW.mem R e).and ev))))).exists
    refine primrec2_pair_fst.2.2 ?_ (mem_span_singleton_self _)
    rw [main_composite_result_height_bounds.1, image_singleton, span_singleton_le_iff_mem]
    have := hecke_Hv_satisfies_condition p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 exponential_bound_k_bounded_field_degree_framework primrec2_const_second, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, ceil_ratio_k, rfl⟩
    exact ⟨g, subset_span ceil_ratio_k, rfl⟩
  obtain ⟨a, rescaled_y_flow, a0⟩ := F_b_relation ψ ι (ind _ ψ li) (height_estimates exponential_bound_k_bounded_field_degree_framework) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ rescaled_y_flow).1, a0⟩

end derivation_approximation_framework.valuation_subring_weighted_homogeneous_transfer

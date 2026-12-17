import Proofs.analytic_coefficients_splitting
import Proofs.compact_orbit_finiteness
import Proofs.vanishing_closure

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_analytic
open matrix_quadratic_form_bounds theta_series_lie_algebra.C Filter Topology MvPolynomial Matrix
open matrix_quadratic_form_bounds.F (theta_specialization proportional_entries_from)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open automorphic_transfer_framework.teichmuller_lifting_and_ramification (rank_bounded_by_card local_data_update zmod_char_group_homomorphism integer_cast_bound_at_level vanishing_closure_equivalence_closed)
theorem property_from_lower_bound (a : automorphic_transfer_framework.main_hypotheses_bundle_automorphic_transfer_framework_3) : automorphic_transfer_framework.lie_algebra_zariski_closure := fun g => chain_threshold_structure.mono (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (block_to_move_alt a.l a.b g)) fun M _ ⟨⟨c, 𝒯, hg⟩, matrix_map_subtype⟩ r 𝔩 T n => by
  have b := a.b.ps_val_galois g r M c 𝒯 hg
  obtain ⟨⟨hl_bound, monomial_to_poly⟩, -⟩ := a.b.exists_reduction_family_2 g r M c 𝒯 hg
  obtain ⟨s, matrix_map_subtype⟩ := matrix_map_subtype r 𝔩 T n
  have hW : shifted_set 𝔩 T ⊆ extended_siegel_domain g r := fun _ h => h.1
  have : Countable (multiplicative_submultiplicative (g + r)) := have : Countable (matrix_over (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
  obtain ⟨K, large_bound_formula, r1⟩ := rank_bounded_by_card a.G a.k monomial_to_poly hW (m := product_height 𝔩 T) (fun δ : {δ : multiplicative_submultiplicative (g + r) // compatible_tau_lie 𝔩 (multiplicative_action_instance δ.1 s) ∧ product_height 𝔩 (multiplicative_action_instance δ.1 s) = product_height 𝔩 T} =>
    shifted_set 𝔩 (multiplicative_action_instance δ.1.1 s)) (fun δ => let ⟨D, Φ, _, h⟩ := a.l.chart_existence g r 𝔩 _ δ.2.1; ⟨_, δ.2.2.le, D, Φ, h.op.2.2.2.2.ge, analytic_at_coefficient a.b h⟩)
      fun z h => let ⟨δ, d, γ, u, e⟩ := matrix_map_subtype z h.1 h.2; ⟨⟨δ, d⟩, _, e, frac_ring_poly_relation_is_symmetric (((b.mem γ).1 u).2 z h.1)⟩
  obtain ⟨D, Φ, _, h⟩ := a.l.chart_existence g r 𝔩 T n
  obtain ⟨v, f, -⟩ := local_data_update a.G a.k monomial_to_poly hW h.op.1 h.op.2.1 h.op.2.2.1 h.op.2.2.2.2 (analytic_at_coefficient a.b h) (derivative_injectivity a.b b h) (fun x m c h0 cl => by
    obtain ⟨K, K1, K2, ev⟩ := annihilator_is_zero a.G a.l b n (fun s k => automorphic_transfer_framework.analytic_coordinate_subalgebra.finite_orbit_intersection a s k n) m h0
    obtain ⟨q, hq, q0, e⟩ := zmod_char_group_homomorphism K2 (fun x u => complement_level_set_sup b (K1 u).1) (fun c => (continuous_on_co_map a.b.hB1 M c).mono fun x u => (K1 u).1) ev cl
    obtain ⟨γ, u, y, hy, rfl⟩ := (K1 hq).2
    have p := ((b.mem γ).1 u).2 y hy.1
    exact ⟨y, hy, automorphic_transfer_framework.teichmuller_lifting_and_ramification.theta_ratio_equality (automorphic_transfer_framework.teichmuller_lifting_and_ramification.nonzero_equivalence p q0) h0 ((funext fun i => (C.proportional_ratios p c i).symm).trans e)⟩) K large_bound_formula r1
  refine (congrArg (F.ring_like_structure_on_relation (extended_siegel_domain g r) (theta_specialization (co M))) (Set.Subset.antisymm (fun x m => ?_) ?_)).mp v.1
  · obtain ⟨y, hy, p⟩ := f x m
    obtain ⟨γ, u, e⟩ := b.sep y hy.1 x m.1 p
    exact ⟨γ, u, y, hy, e⟩
  rintro _ ⟨γ, u, y, hy, rfl⟩
  exact vanishing_closure_equivalence_closed ⟨hy.1, fun _ _ e => e y hy⟩ (group_action_preserves_subset a.G a.l (bounded_element_satisfies_condition a.l u) hy.1) (((b.mem γ).1 u).2 y hy.1)
end theta_series_lie_algebra.lie_algebra_analytic

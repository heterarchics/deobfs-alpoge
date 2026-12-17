import Proofs.inductive_fiber_predicates
import Proofs.lie_algebra_zariski_closure

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_analytic
open matrix_quadratic_form_bounds theta_series_lie_algebra.C Filter Topology MvPolynomial Matrix
open matrix_quadratic_form_bounds.F (theta_specialization proportional_entries_from)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (f : frobenius_lift_theta_axioms_bundle) {𝒯 : Finset (Finset (separating_model_data g M))} (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) {𝔩 : Lie (g + r)} {T : triplet_structure (g + r)}
include l f in
theorem _root_.diophantine_height_bound.block_to_move_alt {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (g : ℕ) : good_triples_height.holds_for_all_matrices infinite_place_coefficient_data g fun M => ∀ r (𝔩 : Lie (g + r)) T, compatible_tau_lie 𝔩 T → ∃ s, ∀ z ∈ extended_siegel_domain g r,
    (∀ f ∈ theta_specialization (co M), (∀ y ∈ shifted_set 𝔩 T, f y = 0) → f z = 0) → ∃ δ : multiplicative_submultiplicative (g + r), (compatible_tau_lie 𝔩 (multiplicative_action_instance δ.1 s) ∧ product_height 𝔩 (multiplicative_action_instance δ.1 s) = product_height 𝔩 T) ∧
      ∃ γ ∈ star_preserves_lie_bracket g r M, multiplicative_action_instance γ.1 z ∈ shifted_set 𝔩 (multiplicative_action_instance δ.1 s) := good_triples_height.holds_for_all_matrices.mono (lb.pair g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  have m := (q T n.1).1.weight_meets_normalizer l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : pair_well_formed g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.sl_condition g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, q_bracket_bound, pm_identity⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, abs_le_one_cases⟩ := (pm_identity z hz s s2.1).1 fun P hP => (q_bracket_bound P hP).2.elim fun k hk =>
    h _ (box_sum_over_finite_set (co M) (co M s) hk) fun y hy => (pm_identity y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [gl_rep_one, gl_rep_one]
      exact ⟨m.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset le T hy), s2, ((l.orbit_topology g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.orbit_topology g r 𝔩 _ ((((l.orbit_stabilizer_axioms_2 g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.point_stabilizer_le_submodule l).trans inf_le_right))).2.1 _ abs_le_one_cases
  have e := (l.rank_exchange g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 abs_le_one_cases c2).2.1
  rw [s2.rank_formula_two_times_dim l c2, m.rank_formula_two_times_dim l c1, ← (l.rank_exchange g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (y_in 𝔩 c1.1)⟩
end theta_series_lie_algebra.lie_algebra_analytic
end
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_analytic
open matrix_quadratic_form_bounds theta_series_lie_algebra.C Filter Topology MvPolynomial Matrix
open matrix_quadratic_form_bounds.F (theta_specialization proportional_entries_from)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open automorphic_transfer_framework.teichmuller_lifting_and_ramification (rank_bounded_by_card local_data_update zmod_char_group_homomorphism integer_cast_bound_at_level vanishing_closure_equivalence_closed)
theorem _root_.diophantine_height_bound.property_from_lower_bound {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (a : automorphic_transfer_framework.main_hypotheses_bundle_automorphic_transfer_framework_3) : diophantine_height_bound.lie_algebra_zariski_closure infinite_place_coefficient_data := fun g => good_triples_height.holds_for_all_matrices.mono (good_triples_height.holds_for_all_matrices.tower_le_prod (lb.good g) (diophantine_height_bound.block_to_move_alt a.l a.b lb g)) fun M _ ⟨⟨c, 𝒯, hg⟩, matrix_map_subtype⟩ r 𝔩 T n => by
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
end

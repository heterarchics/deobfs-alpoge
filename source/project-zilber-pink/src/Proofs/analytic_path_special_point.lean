import Proofs.inductive_fiber_predicates
import Proofs.partial_coroot_ordering

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace automorphic_transfer_framework.J
open almost_complex_lattice_automorphic automorphic_transfer_framework.L augmented_filter_structure matrix_quadratic_form_bounds.F Module Matrix Metric Filter Topology MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds smooth_decay_condition is_algebraically_dependent triplet_structure)
open theta_series_lie_algebra (pair_well_formed)
open theta_series_lie_algebra.N (analytic_on_nhd_composition analytic_unit_composition unit_ball_iff special_vector_sum_or_zero analytic_preserved_under_scaling unit_eigenvalue_nonzero monomial_preserves_analyticity subset_X)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}
set_option maxHeartbeats 800000 in
theorem _root_.diophantine_height_bound.analytic_path_special_point_under_full_hypotheses {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) (monomial_to_poly : diophantine_height_bound.property_existence_and_separation infinite_place_coefficient_data) (as : diophantine_height_bound.property_growth_bound infinite_place_coefficient_data) (al : diophantine_height_bound.property_dimension_bound infinite_place_coefficient_data) : diophantine_height_bound.analytic_extension_criterion infinite_place_coefficient_data := fun g =>
    good_triples_height.holds_for_all_matrices.mono (good_triples_height.holds_for_all_matrices.tower_le_prod (good_triples_height.holds_for_all_matrices.tower_le_prod (lb.good g) (al g)) (good_triples_height.holds_for_all_matrices.tower_le_prod (as g) (monomial_to_poly g)))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, al⟩, as, monomial_to_poly⟩ r 𝔲 D h3 B κ _ θ hl_bound hb V Z x₁ hV hx hO one_point_weighted_sum_probabilistic_independence_bounds hr => by
  obtain ⟨c₀, hc⟩ := ((a.b.ps_val_galois g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.spectrum_ncard hO.1)
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (hb.model.ne _ (hx.2.2.1 0 (mem_ball_self one_pos)))
  obtain ⟨⟨_, m⟩, -⟩ := monomial_to_poly r 𝔲 D h3 B κ θ hl_bound hb
  replace al := al r 𝔲 D h3 B κ θ hl_bound hb
  have c1 := theta_series_lie_algebra.N.co_preserves_analyticity a.b hx.1 M
  obtain ⟨x, hT, e0, h1, h_g3_fixed, h4⟩ := modification_preserving_properties x₀ m_divisible_by_three hx (P := fun p => ((theta_series_lie_algebra.co M p.1 (none, c₀) ≠ 0 ∧ theta_series_lie_algebra.monomial_two_var D.α (theta_series_lie_algebra.co M p.1) i₀ ≠ 0) ∧
    θ p.2 j₀ ≠ 0) ∧ (∀ i, theta_series_lie_algebra.monomial_two_var Z.β (theta_series_lie_algebra.co M p.1) i ≠ 0 ∧ theta_series_lie_algebra.monomial_two_var Z.β' (theta_series_lie_algebra.co M p.1) i ≠ 0) ∧ p ∈ V ∧ p.1 ∈ Z.Z)
    ((((unit_eigenvalue_nonzero c1 hc).and (unit_eigenvalue_nonzero (monomial_preserves_analyticity c1 D.α) hi)).and (unit_eigenvalue_nonzero (theta_composition_preserves hx hb) hj)).and
      ((eventually_all.2 fun i => (unit_eigenvalue_nonzero (monomial_preserves_analyticity c1 Z.β) (hO.2 i).1).and (unit_eigenvalue_nonzero (monomial_preserves_analyticity c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) one_point_weighted_sum_probabilistic_independence_bounds)))
  have n0 : ∀ t ∈ ball (0 : ℂ) 1, slice_by_index (theta_series_lie_algebra.co M) θ (x t) ((none, c₀), j₀) ≠ 0 ∧ slice_by_index D.θ θ (x t) (i₀, j₀) ≠ 0 := fun t h =>
    ⟨mul_ne_zero (h1 t h).1.1.1 (h1 t h).1.2, mul_ne_zero (h1 t h).1.1.2 (h1 t h).1.2⟩
  obtain ⟨l, a1, a2, a3⟩ := as h3 r B κ θ hl_bound hb x _ hT fun t h => (n0 t h).1
  rw [e0] at hr ⊢
  have c2 := theta_series_lie_algebra.N.co_preserves_analyticity a.b hT.1 M
  have abs_le_one_cases : smooth_decay_condition fun t => slice_by_index D.θ θ (x t) := fun i => (monomial_preserves_analyticity c2 D.α i.1).fun_mul (theta_composition_preserves hT hb i.2)
  replace c2 : smooth_decay_condition fun t => slice_by_index (theta_series_lie_algebra.co M) θ (x t) := fun i => (c2 i.1).fun_mul (theta_composition_preserves hT hb i.2)
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := theta_series_lie_algebra.N.existence_of_minimal_neighborhood a.G m abs_le_one_cases fun t h => ⟨implies_range_in_ball hT t h, (n0 t h).2⟩
  have main_result_step_three : smooth_decay_condition fun t => proportional_entries_from (slice_by_index D.θ θ) (i₀, j₀) (x t) := fun i => (abs_le_one_cases i).fun_div (abs_le_one_cases _) fun t h => (n0 t h).2
  have linear_bound_coefficient : smooth_decay_condition fun t => proportional_entries_from (slice_by_index (theta_series_lie_algebra.co M) θ) ((none, c₀), j₀) (x t) := fun i => (c2 i).fun_div (c2 _) fun t h => (n0 t h).1
  have h_val_eq_max := (a.G.f.trans_degree_bound _ _ _ _ _ main_result_step_three linear_bound_coefficient W_Ex_zero_if_EE_eigen).2 fun j => theta_series_lie_algebra.N.algebraic_dependence_polynomial_lie_extension_analytic a.k main_result_step_three (f := fun t => proportional_entries_from (slice_by_index (theta_series_lie_algebra.co M) θ) ((none, c₀), j₀) (x t) j)
    (fun _ => linear_bound_coefficient j) fun t ht => theta_series_lie_algebra.N.is_algebraic_of_adjoin_range_div (x := slice_by_index D.θ θ (x t)) (n0 t ht).2 (tensor_product_independence (h1 t ht).1.1.2 (h1 t ht).1.2
      (((a.b.local_analytic_stratification g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.1.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2) _ j)
  have ackermann_bound_by_A := a3 _ _ (order_bound_from_local_containment a choice_q_H_pi_bound hT a1 a2) h_val_eq_max
  have a_le_t_minus_invR_times_J_with_Q := a3 _ _ (h_g3_fixed _ (hr l a1 (h4 _ _ a1 a2))) h_val_eq_max
  have L := (l1 g r B).2
  have nm := fun p h => ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1
  have combine_tori := fun p h => (al _ p (nm p h) le_sup_right).2
  have m0 := subset_X w_of_EE_identity.1 w_of_WEx_identity
  obtain ⟨n1, shift_two⟩ := submodule_finrank_identity a D.symm a1
  obtain ⟨degree_triple, square_cubic_bound⟩ := submodule_finrank_identity a D.symm (inf_fiber_intersection a a1 (nm _ m0)).1
  have triple_product_cubic_bound := subset_implies_order_leq l1 degree_triple (inf_fiber_intersection a n1 (nm _ m0)).1 (order_leq_implies_subset ⟨le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right), le_rfl⟩)
  have product_bound_cubic_analytic_iteration_bounds := theta_series_lie_algebra.lie_ideal_monotone (inf_le_inf_left (pair_well_formed g 𝔲) (inf_le_left (a := l) (b := combined_lie_algebra 𝔲 (x 0))).1) (x 0).1
  refine ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => ?_⟩
  obtain ⟨γ, u, δ, v, z, w, e⟩ := W_cubed_zero _ (al _ _ n1 le_sup_left).1.1 (fun t h => element_in_closure (order_leq_implies_subset (l := l) (k := (pair_well_formed g 𝔲 ⊔ l.1, l.2)) ⟨le_sup_right, le_rfl⟩ (a2 t h))) hτ
  have main_hypotheses_chain_one_2 := ((((L _ _).2 n1).2.2.1 z w).2.2.2 𝔲 le_sup_left)
  have h_cubic_analytic_bound := (transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 D.symm (theta_series_lie_algebra.bounded_element_satisfies_condition a.l u) (set_antitone_in_M x₀.lv _ h3 v) (((L _ _).2 n1).2.1 w)).2.2
  have product_bound_cubic := combine_tori τ (subset_X w_of_EE_identity.1 hτ)
  have h_bound_2 := combine_tori _ m0
  rw [← show τ = map_submodule_by_linear γ δ z from e] at h_cubic_analytic_bound
  simp only [closure_transfer_across_spans]
  omega
end automorphic_transfer_framework.J
end

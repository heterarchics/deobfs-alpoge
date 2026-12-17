import Proofs.inductive_fiber_predicates
import Proofs.lie_zero_set_characterization

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace automorphic_transfer_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.L augmented_filter_structure matrix_quadratic_form_bounds.F Module Matrix Metric Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}
theorem _root_.diophantine_height_bound.brumerkraemer_bound {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (from_a : submodule_correspondence_property) (weighted_matrix_sum : diophantine_height_bound.rank_comparison_and_fiber_condition infinite_place_coefficient_data) (al : diophantine_height_bound.property_dimension_bound infinite_place_coefficient_data) : diophantine_height_bound.base_property_quantifier infinite_place_coefficient_data fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, compatible_tau_lie l x →
    is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (jet_universe_contains_special_set M (shifted_set l x)) ∧ dim (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (jet_universe_contains_special_set M (shifted_set l x)) = product_height l x := fun g =>
  good_triples_height.holds_for_all_matrices.mono (good_triples_height.holds_for_all_matrices.tower_le_prod (good_triples_height.holds_for_all_matrices.tower_le_prod (weighted_matrix_sum g) (al g)) (lb.simultaneous_vanishing_point g)) fun M _ ⟨⟨weighted_matrix_sum, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
    obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
    have e : ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) = ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) := funext fun W => propext
      ((((weighted_matrix_sum r _ 𝒟 h3 B κ θ 𝒯 b).2.1 ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => by
        have hp := theta_series_lie_algebra.N.subset_X c u
        obtain ⟨v1, v2⟩ := (orbit_under_symmetric_subspace a from_a 𝒟.symm hp).1 v
        obtain ⟨S, s1, s2⟩ := (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
        have : S = 0 := by simpa [theta_series_lie_algebra.extend_scalars_submodule_theta_series_lie_algebra] using s1
        rwa [show z = p from Prod.ext (by rw [s2, this]; simp [theta_series_lie_algebra.corner_pair]) v2]))
    have e1 : is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) = is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) := by unfold matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3; rw [e]
    have e2 : dim (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) = dim (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) := by unfold matrix_quadratic_form_bounds.F.dim matrix_quadratic_form_bounds.F.irreducible_chain_indices; rw [e1]
    simpa only [e1, e2, finrank_bot, add_zero] using al r _ 𝒟 h3 B κ θ 𝒯 b l x n (bot_le_lie_ideal a _)
end automorphic_transfer_framework
end
noncomputable section
namespace automorphic_transfer_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.L augmented_filter_structure matrix_quadratic_form_bounds.F Module Matrix Metric Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}
theorem _root_.diophantine_height_bound.non_special_implies_algebraic_closure {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (from_a : submodule_correspondence_property) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (choice_cp_log_q_bound : sublattice_dimension_bound) (weighted_matrix_sum : diophantine_height_bound.rank_comparison_and_fiber_condition infinite_place_coefficient_data) (monomial_to_poly : diophantine_height_bound.property_existence_and_separation infinite_place_coefficient_data) (al : diophantine_height_bound.property_dimension_bound infinite_place_coefficient_data) : diophantine_height_bound.fiberwise_zariski_density_condition infinite_place_coefficient_data := by
  intro g
  refine good_triples_height.holds_for_all_matrices.mono (good_triples_height.holds_for_all_matrices.tower_le_prod (good_triples_height.holds_for_all_matrices.tower_le_prod (good_triples_height.holds_for_all_matrices.tower_le_prod (weighted_matrix_sum g) (al g)) (good_triples_height.holds_for_all_matrices.tower_le_prod (monomial_to_poly g) (diophantine_height_bound.brumerkraemer_bound lb a from_a weighted_matrix_sum al g)))
    (good_triples_height.holds_for_all_matrices.tower_le_prod (lb.good g) (lb.as g))) ?_
  rintro M M0 ⟨⟨⟨weighted_matrix_sum, al⟩, monomial_to_poly, a0⟩, ⟨c, hl_bound, hg⟩, as⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV ⟨_, y⟩ complex_coeq_id excluded_index T₁ hT₁ rfl h1 h2 t₀ t1
  obtain ⟨⟨h_homogeneous_6, m₀⟩, weighted_matrix_sum, -⟩ := weighted_matrix_sum r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have sep := (monomial_to_poly r 𝔲 𝒟 h3 B κ θ 𝒯 b).2
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine by_contra fun t2 => excluded_index ?_
  have hp := theta_series_lie_algebra.N.subset_X hV complex_coeq_id
  obtain ⟨c₀, hc⟩ := ((a.b.ps_val_galois g r M c hl_bound hg).off _ hp.1).2 none
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 (b.model.ne _ hp.2)
  replace hj : θ y j₀ ≠ 0 := hj
  obtain ⟨T, hT, e0, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := theta_series_lie_algebra.N.modification_preserving_properties a.l hT₁ (P := fun Z => theta_series_lie_algebra.co M Z (none, c₀) ≠ 0 ∧ (Z, y) ∈ V)
    ((theta_series_lie_algebra.N.unit_eigenvalue_nonzero (theta_series_lie_algebra.N.co_preserves_analyticity a.b hT₁ M) hc).and (eventually_of_mem (ball_mem_nhds _ one_pos) h1))
    ⟨t₀, t1, fun e => t2 (by rw [e]; exact theta_series_lie_algebra.y_in _ hp.1)⟩
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT r2 fun t h => (r1 t h).1
  obtain ⟨W, w_of_EE_identity, -, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := theta_series_lie_algebra.N.existence_of_minimal_neighborhood a.G m₀ (T := fun t => ((T t, y) : B.P r))
    (fun i => (theta_series_lie_algebra.N.co_preserves_analyticity a.b hT M i.1).mul_const (θ y i.2)) (i₀ := ((none, c₀), j₀))
    fun t h => ⟨⟨hT.2 t h, hp.2⟩, mul_ne_zero (r1 t h).1 hj⟩
  have a_le_t_minus_invR_times_J_with_Q := a3 1 _ (minimum_exponential_sum_implies_zero_derivative _ h2) fun j => (W_Ex_zero_if_EE_eigen fun i => (j i, j₀)).imp fun P u => ⟨u.1, fun t ht => by
    simpa only [proportional_entries_from, slice_by_index, mul_div_mul_right _ _ hj] using u.2 t ht⟩
  rw [← e0] at a1 a2 a_le_t_minus_invR_times_J_with_Q
  have base_u_squared : B.E.compatible_tau_lie (make_tuple (B.e ∘ .inr) ⊥) (B.shifted_value (T₁ 0, y)) := (right_inclusion_is_embedding B.prod_card_bound).top_divides_y0 (maps_into_E_X hp) (by rw [bool_pair_y_evaluation]; exact trivial_submodule_point_properties hp.2)
  have n : compatible_tau_lie (B := B) (𝔩, make_tuple (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨a1, base_u_squared⟩
  have ackermann_bound_by_A := (choice_cp_log_q_bound g r B _ _ ⊥ n fun v => Iff.of_eq (congrArg (· ∈ (⊥ : nat_le_mul_class B.D.n)) (funext fun i => (coprod_map_apply_inr i).symm))).2
  rw [bot_eq_zero_coproduct_maps_and_lie_subalgebra_structure] at ackermann_bound_by_A
  obtain ⟨integer_matrix_one, total_scale⟩ := a0 _ _ n
  have h_finset_exists : W = jet_universe_contains_special_set M (shifted_set (B := B) (𝔩, make_tuple (B.e ∘ .inr) ⊥) (T₁ 0, y)) := by_contra fun ne => by
    have := ((a.G.f.height_bound_implies_2 _ _ _ (a.G.f.dimension_equals_height _ _ _ _ _ m₀).1).2.2.2.2 W w_of_EE_identity).2 _ integer_matrix_one
      ((W_cubed_zero _ integer_matrix_one.1 fun t h => element_in_closure ((membership_in_product_lie_subalgebra hp).2 ⟨a2 t h, rfl⟩)).ssubset_of_ne ne)
    dsimp only at ackermann_bound_by_A
    omega
  have embed_torsion_mem := h_finset_exists.ge.trans (W_cubed_zero V (((weighted_matrix_sum ⊤).1 V).1 hV).1 fun t h => (r1 t h).2)
  obtain ⟨s1, s2⟩ := join_decomposition_of_relation a 𝒟.symm a1
  have n' : compatible_tau_lie (B := B) (theta_series_lie_algebra.pair_well_formed g 𝔲 ⊔ 𝔩, make_tuple (B.e ∘ .inr) ⊥) (T₁ 0, y) := ⟨s1, base_u_squared⟩
  obtain ⟨q_bracket_bound, pm_identity⟩ := al _ _ n' le_sup_left
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := ((l1 g r B).2 _ _).2 n'
  obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, -⟩ := (l1 g r B).1 𝔲 𝒟.symm _ hp
  have nm := fun x hx => (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 𝒟.symm x hx).1).1
  refine ⟨_, q_bracket_bound, element_in_closure matrix_right_inverse, fun z hz => ?_, not_lt.1 fun lt => t2 (fin24_to_fin4_integer_table _ _ double_submodule_via_product.1 (fun t h => ?_) t₀ t1), fun z hz => ?_⟩
  · have growth_rate_param := theta_series_lie_algebra.N.subset_X q_bracket_bound.1 hz
    obtain ⟨γ, i, δ, d, z₁, v, e⟩ := hz
    obtain ⟨v1, v2⟩ := (membership_in_product_lie_subalgebra hp).1 v
    obtain ⟨Z, v3, bound_g_by_beta_J⟩ := s2 _ v1
    have one_point_weighted_sum_probabilistic_independence_bounds : (Z, y) ∈ B.X r := ⟨v3.1, hp.2⟩
    exact theta_series_lie_algebra.N.F_equivalence_transfer hV (embed_torsion_mem (element_in_closure ((membership_in_product_lie_subalgebra (z := (Z, y)) hp).2 ⟨v3, rfl⟩))) growth_rate_param
      ((sep _ one_point_weighted_sum_probabilistic_independence_bounds z growth_rate_param).2 ⟨γ, i, δ, d, z₁, (orbit_under_symmetric_subspace a from_a 𝒟.symm one_point_weighted_sum_probabilistic_independence_bounds).2 ⟨bound_g_by_beta_J, v2⟩, e⟩)
  · refine ((pair_four_eq_neg_2 _ double_submodule_via_product).2.2.2.2 ?_ ((membership_in_product_lie_subalgebra (z := (T t, y)) hp).2 ⟨theta_series_lie_algebra.lie_ideal_kernel_subset le_sup_right _ (a2 t h), rfl⟩)).1
    rw [inf_eq_right.2 (show ((theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_sup_left, bot_le⟩), triple_product_of_t_minus_one_is_zero]
    omega
  · obtain ⟨γ, i, δ, d, z₁, v, rfl⟩ := hz
    obtain ⟨m1, -, double_poly_map⟩ := transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 𝒟.symm (theta_series_lie_algebra.bounded_element_satisfies_condition a.l i) (set_antitone_in_M x₀.lv _ h3 d) (matrix_left_inverse v)
    have one_le_y_x := (al _ _ (nm _ m1) le_sup_right).2
    have y2 := (al _ _ (nm _ hp) le_sup_right).2
    have h_zero_set_cover := (unit_shift_lemma z₁ v).2.2.2 𝔲 le_sup_left
    have def_delta_weighted_term := (((((l1 g r B).2 _ _).2 (pair_four_eq_neg_2 _ (nm _ hp)).1).2.2.2 _ double_submodule_via_product).2.2.1)
    rw [inf_eq_right.2 (show ((theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) : B.L r) ≤ _ from ⟨le_inf le_sup_left le_sup_right, bot_le⟩), triple_product_of_t_minus_one_is_zero] at def_delta_weighted_term
    exact (by omega : ∀ s s' w u m m' m₁ k k', s + u = m → s' + u = m' → m = m₁ → m₁ + k ≤ m' + k' → u ≤ k → w + u = k' → s ≤ s' + w)
      _ _ _ _ _ _ _ _ _ one_le_y_x y2 double_poly_map h_zero_set_cover def_delta_weighted_term pm_identity
end automorphic_transfer_framework
end

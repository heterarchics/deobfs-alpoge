import Proofs.galois_stability_bound_framework
import Proofs.centralizer_subgroup
import Proofs.automorphic_form_orbit

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.galois_stability_and_bound_framework.automorphic_pair_conclusion
open almost_complex_lattice_automorphic U.main_hypotheses_bundle_automorphic_transfer_framework_2 B.separating_model_data Pointwise

theorem co_exp_ad_eq_xi : period_axiom := fun n L J _ J' m M R r θ ζ a => by
  have h := orbit_set_invariance L m
  have h2 := dimension_invariance_orbit L m
  obtain ⟨θ', p, q⟩ : ∃ θ', good_condition_for_theta L (affine_set L J') (good_dim L J') (tag_of L J') θ' M R ζ ∧
      orbit_set_of_theta L (affine_set L J') (good_dim L J') θ' = orbit_set_of_theta L (affine_set L J) (good_dim L J) θ := by
    rw [h, h2, indep_J_ackermann_dominated_approximation_5 h]
    exact ⟨θ, (iff_good_condition L).1 a, rfl⟩
  replace q : span_membership_set L J' θ' = span_membership_set L J θ := q
  refine ⟨θ', (iff_good_condition L).2 p, fun C k c ⟨b, e⟩ => ⟨fun Γ i V v r' Θ δ D e K e0 f z ⟨⟨w, l, o⟩, s, t⟩ u => ?_, ?_⟩⟩
  · obtain ⟨tiling_type, p', q'⟩ : ∃ tiling_type : Fin r' → (Fin n → Fin (good_dim L J') → ℂ) → ℂ,
        (∀ i, automorphic_form_growth_condition L (affine_set L J') (good_dim L J') (Γ ⊓ tag_of L J' M) w (tiling_type i)) ∧
          orbit_set_of_theta L (affine_set L J') (good_dim L J') tiling_type = orbit_set_of_theta L (affine_set L J) (good_dim L J) Θ := by
      rw [h, h2, indep_J_ackermann_dominated_approximation_5 h]
      exact ⟨Θ, fun i => (automorphic_equiv_definition L).1 (o i), rfl⟩
    replace q' : span_membership_set L J' tiling_type = span_membership_set L J Θ := q'
    have := b Γ (by unfold witt_eval2_map_commute; rwa [admissible_transform_invariance h]) V (by rwa [vanishing_locus_orbit_invariance h h2]) r' tiling_type δ D e K e0 f z
      ⟨⟨w, l, fun i => (automorphic_equiv_definition L).2 (p' i)⟩, by rwa [q', h, indep_J_ackermann_dominated_approximation_5 h], by rwa [q, q', h]⟩ (by unfold polynomially_defined_subset; rwa [q', h])
    unfold bounded_separated_set_def polynomially_defined_subset at this ⊢
    rwa [q, h, maximal_irreducible_component_invariance h h2, indep_J_ackermann_dominated_approximation_3 h h2, quotient_set_condition_independent_of_J h, indep_J_ackermann_dominated_approximation_4 h] at this
  · unfold least_set_intersection_property_fast_growing_bounds_algebraic polynomially_definable_set galois_scheme_definitions at e ⊢
    rwa [q, h, indep_J_ackermann_dominated_approximation_5 h, admissible_transform_invariance h, maximal_irreducible_component_invariance h h2, indep_J_ackermann_dominated_approximation_3 h h2, quotient_set_condition_independent_of_J h, indep_J_ackermann_dominated_approximation_4 h] at e

theorem shift {G A : Type} [Group G] [MulAction G A] {Γ Λ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
    {K K' K'' : ℕ → Set A → Prop} (p : equivariance_data Γ T j C C' S S' K K') (q : equivariance_data Λ T' j' C C'' S S'' K K'') (l : Γ ≤ Λ) {Y Z : Set A}
    (y : B.separating_model_data.nat_le_mul_class C' Y) (z : S' Z) (h : Y ⊆ galois_span Λ Z) : ∃ Z', S' Z' ∧ Y ⊆ Z' ∧ prod_pow_units C' Z' = prod_pow_units C' Z := by
  obtain ⟨Z, s, rfl⟩ := (p.sp _).1 z
  obtain ⟨Y, y', rfl⟩ := p.swap_sum_components y
  obtain ⟨t, m, e⟩ := q.ite_choice y' (q.property_B_monotone_in_R s).1 ((subset_group_action_span.trans h).trans (by
    rintro _ ⟨μ, a, _, ⟨γ, b, x, c, rfl⟩, rfl⟩
    exact ⟨μ * γ, mul_mem a (l b), x, c, (mul_smul _ _ _).symm⟩))
  have s' := (q.property_B_monotone_in_R s).2 t (q.t t m)
  exact ⟨_, (p.sp _).2 ⟨_, s', rfl⟩, orbit_monotone_connected_decomposition_group_action e, by
    rw [p.wt_dot_g_diff (q.property_B_monotone_in_R s').1, p.wt_dot_g_diff (q.property_B_monotone_in_R s).1, ← q.wt_dot_g_diff (q.property_B_monotone_in_R s').1, ← q.wt_dot_g_diff (q.property_B_monotone_in_R s).1, orbit_invariant (q.t t m)]⟩

theorem swap_sum_components (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (theta_specialization : good_tuple_structure_polynomial_representation_and_determinant_solvers.analytic_torsor_property) (subgroup_finiteness_property_base : B.efficient_domain_existence) (fiber_norm_scaling : B.normal_subgroup_invariance) (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) : composition_compatibility := fun D M Γ _ ar S V W o l => by
  let := admissible_from_relation D.n
  obtain ⟨n, -⟩ := subgroup_finiteness_property_base D Γ ar
  obtain ⟨-, -, -, shift_two, degree_triple⟩ := n1 _ _ _ n
  obtain ⟨T, t1, t2⟩ := ar.2
  have v : Γ ≤ D.tag_of 1 := fun γ g => good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (ar.1 γ g)
  have sum_bounded_by_next_growth : ∀ γ, preserves_structure D.L D.y₀ γ → ∃ t ∈ t1.toFinset, t⁻¹ * γ ∈ Γ := fun γ g => (t2 γ g).imp fun _ k => ⟨t1.mem_toFinset.2 k.1, k.2⟩
  obtain ⟨N, U, m1, -, ad_J_is_idempotent_cubed, -, transfer_integral_closure⟩ := index_type_constructor (H := D.tag_of 1) (fun γ g => sum_bounded_by_next_growth γ (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv g)) fun γ g => sum_bounded_by_next_growth γ (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv g)
  have i : witt_eval2_map_commute D.L D.y₀ N U.card := ⟨fun γ g => ar.1 γ (m1 g), U, le_rfl, fun γ g => transfer_integral_closure γ (good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv g)⟩
  obtain ⟨P, -, p⟩ := finite_tiling_existence lv theta_specialization subgroup_finiteness_property_base fiber_norm_scaling i ⟨ar.1, _, le_rfl, sum_bounded_by_next_growth⟩ m1 ad_J_is_idempotent_cubed
  obtain ⟨Q, -, q⟩ := finite_tiling_existence lv theta_specialization subgroup_finiteness_property_base fiber_norm_scaling i (Γ := D.tag_of 1) ⟨fun γ g => good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv g, U, le_rfl, fun γ g =>
    (transfer_integral_closure γ (good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv g)).imp fun _ k => ⟨k.1, v (m1 k.2)⟩⟩ (m1.trans v) ad_J_is_idempotent_cubed
  refine ⟨⟨o.1, Set.subset_inter o.2.1 (l.1.2.trans subset_group_action_span)⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  obtain ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := shift p q v a l.1.1 ((b.trans Set.inter_subset_right).trans fun _ ⟨γ, g, k⟩ =>
    ⟨γ, good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (((lv D M).1 γ).1 g).1, k⟩)
  have e : is_irreducible_component_irreducible_component_dimension_3 D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (good_tuple_structure_polynomial_representation_and_determinant_solvers.alternating_form D Γ) := by
    unfold is_irreducible_component_irreducible_component_dimension_3; rw [show ring_like_structure_on_relation D.L D.y₀ Γ = _ from funext fun W => propext (theta_specialization D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.dim D.X (good_tuple_structure_polynomial_representation_and_determinant_solvers.alternating_form D Γ) := by unfold dim irreducible_chain_indices; rw [e]; rfl
  have p := (degree_triple W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, schneider_transcendence_height D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) (m := dim D.L D.y₀ Γ S)
    ⟨Z, integer_matrix_one, total_scale, congrArg sSup power_p_minus_one_in_closure⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, schneider_transcendence_height D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := shift_two _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold codimension_irreducible_component_dimension_3 at *
  omega
end fast_growing_bounds_algebraic.galois_stability_and_bound_framework.automorphic_pair_conclusion

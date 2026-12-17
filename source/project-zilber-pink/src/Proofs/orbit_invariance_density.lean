import Proofs.siegel_parabolic_stabilizer
import Proofs.admissible_map_filter_dim
import Proofs.empty_module_16

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open matrix_quadratic_form_bounds Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M : ℕ}

theorem co_transformation_under_shift (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) {T : triplet_structure (g + (n + 1))} (hT : T ∈ extended_siegel_domain g (n + 1)) (t : ℂ) (k : coefficient_sum_type g (n + 1) M) :
    co M (T + e_is g n t) k = ex ((fin_enum_to_poly_ring k.1 0 : ℂ) * (t * fin_enum_to_poly_ring k.1 0) / 2) * co M T k := by
  obtain ⟨c1, c2, abs_le_one_cases, main_result_step_three⟩ := add_symmetric_preserves_properties l hT (equiv_symm_derivation_property_equivalence (n := n) t)
  rw [e_is, (((bound_iterated g _).1 _ c1).2.2.2 M k).1, (((bound_iterated g _).1 _ hT).2.2.2 M k).1, c2, abs_le_one_cases, main_result_step_three, add_mulVec, dotProduct_add,
    add_div, exp_add_homomorphism, ← mul_assoc, mul_comm]
  congr 3
  simp [smul_mulVec, single_mulVec, dotProduct, Function.update_apply]
theorem orbit_characterization_siegel_parabolic_covering (l : symplectic_orbit_axioms_bundle) {T T' : triplet_structure (g + (n + 1))} (hT : T ∈ extended_siegel_domain g (n + 1)) :
    T' ∈ shifted_set (pair_well_formed g (sub_zero_one n)) T ↔ ∃ t, T' = T + e_is g n t := by
  rw [(((l.orbit_stabilizer_axioms_2 g _).2.2 T hT).2.2.2.2.2 _ elements_symmetric).2.2.2]
  exact ⟨fun ⟨S, a, b⟩ => let ⟨t, e⟩ := mem_iff_scalar_single.1 a; ⟨t, by rw [b, e_is, e]⟩, fun ⟨t, e⟩ => ⟨_, mem_iff_scalar_single.2 ⟨t, rfl⟩, e⟩⟩
theorem analytic_on_orbit (l : symplectic_orbit_axioms_bundle) (bound_iterated : germ_valuation_axioms) {T : triplet_structure (g + (n + 1))} (hT : T ∈ extended_siegel_domain g (n + 1)) {f : triplet_structure (g + (n + 1)) → ℂ}
    (hf : f ∈ F.theta_specialization (co M)) : AnalyticOnNhd ℂ (fun t => f (T + e_is g n t)) Set.univ := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine fun t _ => analyticAt_eval_mvPolynomial (fun i => ?_) P
  simp only [co_transformation_under_shift l bound_iterated hT, ex]
  fun_prop
theorem finrank_one : Module.finrank ℚ (sub_zero_one n) = 1 := finrank_span_singleton fun e => by simpa using congrFun (congrFun e 0) 0

variable (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hg : good_function_structure_probabilistic_independence_bounds g M c 𝒯)
  {D : cell_lifting_data g (n + 1) M (sub_zero_one n)} {D₀ : cell_lifting_data g (n + 1) M ⊥}
include b hg in
theorem separation_iff_pointwise {W : Set (triplet_structure (g + (n + 1)))} : F.ring_like_structure_on_relation (extended_siegel_domain g (n + 1)) D.theta_specialization W ↔
    F.ring_like_structure_on_relation (extended_siegel_domain g (n + 1)) (F.theta_specialization (co M)) W ∧ ∀ T ∈ W, shifted_set (pair_well_formed g (sub_zero_one n)) T ⊆ W := by
  have := ((b.transc_rank_props g _ M c 𝒯 hg _ D).2.1 ⊤).2.1 W
  rwa [Subfield.coe_top] at this
include G l k b hg in
theorem dimension_increases_by_one {W : Set (triplet_structure (g + (n + 1)))} (h : F.is_irreducible_component_irreducible_component_dimension_3 (extended_siegel_domain g (n + 1)) D.theta_specialization W) :
    F.is_irreducible_component_irreducible_component_dimension_3 (extended_siegel_domain g (n + 1)) (F.theta_specialization (co M)) W ∧
      F.dim (extended_siegel_domain g (n + 1)) (F.theta_specialization (co M)) W = F.dim (extended_siegel_domain g (n + 1)) D.theta_specialization W + 1 := by
  have H : derivation_basis_structure := ⟨G.f.gram_det_bounds, G.f.diff_order_2, l.seminorm_axioms_2, l.symplectic_embedding_axioms_2, l.orbit_decomposition_axioms_2, l.complex_conjugation_axioms_2⟩
  obtain ⟨c1, c2⟩ := (separation_iff_pointwise b hg).1 h.1
  have core : ∀ Y, F.ring_like_structure_on_relation (extended_siegel_domain g (n + 1)) (F.theta_specialization (co M)) Y →
      F.ring_like_structure_on_relation (extended_siegel_domain g (n + 1)) D.theta_specialization {T ∈ extended_siegel_domain g (n + 1) | ∀ t, T + e_is g n t ∈ Y} := fun Y discriminant_coeff =>
    (separation_iff_pointwise b hg).2 ⟨separation_sufficient_condition (fun _ h => h.1) fun T hT z_j_not_in_T => by
      obtain ⟨t, ht⟩ := not_forall.1 fun h => z_j_not_in_T ⟨hT, h⟩
      obtain ⟨f, x, y, z⟩ := separation_elimination (separation_pullback_along_map (a := fun T => T + e_is g n t) (fun T h => shift_preserves_siegel_parabolic_covering H h t) _ id
        (fun T h => ⟨1, one_ne_zero, by rw [one_smul]; exact funext (co_transformation_under_shift l b.hB1 h t)⟩) discriminant_coeff) hT fun h => ht h.2
      exact ⟨f, x, fun q hq => y q ⟨hq.1, hq.2 t⟩, z⟩, fun T hT T' h' => by
      obtain ⟨t, rfl⟩ := (orbit_characterization_siegel_parabolic_covering l hT.1).1 h'
      exact ⟨h'.1, fun u => by rw [shift_additive_siegel_parabolic_covering_3 H hT.1]; exact hT.2 _⟩⟩
  have z0 : ∀ T : triplet_structure (g + (n + 1)), T + e_is g n 0 = T := fun T => by
    rw [e_is, zero_smul, show corner_pair g (0 : triplet_structure (n + 1)) = 0 from (block_embedding_linear_map_theta_series_lie_algebra g _).map_zero, add_zero]
  have e2_matrix_product : F.is_irreducible_component_irreducible_component_dimension_3 (extended_siegel_domain g (n + 1)) (F.theta_specialization (co M)) W := ⟨c1, h.2.1, fun Y Z discriminant_coeff nat_matrix_to_int s => by
    refine (h.2.2 _ _ (core Y discriminant_coeff) (core Z nat_matrix_to_int) fun T hT => ?_).imp (fun x T hT => z0 T ▸ (x hT).2 0)
      fun x T hT => z0 T ▸ (x hT).2 0
    have m := v_subset_x c1 hT
    by_contra hn
    obtain ⟨t, ht⟩ := not_forall.1 fun h => hn (Or.inl ⟨m, h⟩)
    obtain ⟨u, hu⟩ := not_forall.1 fun h => hn (Or.inr ⟨m, h⟩)
    obtain ⟨f, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := separation_elimination discriminant_coeff (shift_preserves_siegel_parabolic_covering H m t) ht
    obtain ⟨f', one_le_y_x, y2, h_zero_set_cover⟩ := separation_elimination nat_matrix_to_int (shift_preserves_siegel_parabolic_covering H m u) hu
    exact ((analytic_on_orbit l b.hB1 m x1).eq_zero_or_eq_zero_of_mul_eq_zero (analytic_on_orbit l b.hB1 m one_le_y_x) (fun w _ =>
      mul_eq_zero.2 ((s (c2 T hT ((orbit_characterization_siegel_parabolic_covering l m).2 ⟨w, rfl⟩))).imp (c0_prime_bound _) (y2 _))) isPreconnected_univ).elim
      (fun e => n0_times_c0_cubed_bound (e t trivial)) fun e => h_zero_set_cover (e u trivial)⟩
  refine ⟨e2_matrix_product, ?_⟩
  obtain ⟨⟨hl_bound, product_height⟩, relation_monotone_zero_level⟩ := b.exists_reduction_family_2 g (n + 1) M c 𝒯 hg
  obtain ⟨s, hs⟩ := ((G.f.valuation_bounds_3 _ _ _ D.θ).1 W h.1).1
  obtain ⟨_, _, K, -, matrix_left_inverse, unit_shift_lemma, -, -, bounded_isotropic_set_cardinality⟩ := alg_closed_countable_extension s
  have large_bound_formula : F.ring_like_structure_on_relation (extended_siegel_domain g (n + 1)) (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ K) W := uniform_eqicontinuity_widen_family (Subfield.closure_le.2 bounded_isotropic_set_cardinality) hs
  obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity⟩ := (b.transc_rank_props g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.lie_adjoint_bilinear_forms _ _ _ _ _ product_height).1 W K e2_matrix_product (Set.countable_coe_iff.1 unit_shift_lemma)
  have m := v_subset_x c1 p1
  have e1 : F.unit_avoidance_subset (extended_siegel_domain g (n + 1)) (co M) K p = W := (trunc_sub_x ((pm_identity W).1 large_bound_formula).1 p1).antisymm p2
  have e2 : D.unit_avoidance_subset K p = W := (trunc_sub_x large_bound_formula p1).antisymm fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (q_bracket_bound hf)⟩
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 (product_height.ne p m)
  have g_inverse_lipschitz := (((G.f.lie_adjoint_bilinear_forms _ _ _ _ _ product_height).2 relation_monotone_zero_level K matrix_left_inverse p m).2 c₀ h₀).2
  have eventually_property_c_at_top := (ev_negation_identity p m).2.2.1 matrix_left_inverse
  have bounded_height_and_index_main_implication := (ev_negation_identity p m).2.2.2 ((c2 p p1).trans p2)
  rw [e1] at g_inverse_lipschitz
  rw [e2] at eventually_property_c_at_top
  rw [finrank_one] at bounded_height_and_index_main_implication
  rw [eventually_property_c_at_top, ← bounded_height_and_index_main_implication]
  exact eq_of_forall_le_iff fun j => (g_inverse_lipschitz j).trans ((k.hRK _ _ K _ _ (product_height.ne p m) (product_height.ne p m)).1 c₀ h₀ j).symm
include G l in
theorem dense_set_propagation {S : Set (triplet_structure (g + (n + 1)))} (h : D₀.is_toric_image_set S) {x : triplet_structure (g + (n + 1))} (hx : x ∈ extended_siegel_domain g (n + 1))
    (s : shifted_set (pair_well_formed g (sub_zero_one n)) x ⊆ S) : D.is_toric_image_set S := by
  obtain ⟨𝔥, T, a, -, rfl⟩ := h
  obtain ⟨-, nu, mu, -⟩ := ((l.orbit_stabilizer_axioms_2 g _).2.2 x hx).2.2.2.2.2 _ elements_symmetric
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.chart_existence g _ _ x nu
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, -, n0_mul_pow_three_le_no⟩ := ch.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := l.analytic_range_containment_2 g _ _ Dc Φ ((fun γ : multiplicative_submultiplicative (g + (n + 1)) => multiplicative_action_instance γ.1 '' shifted_set 𝔥 T) '' (star_preserves_lie_bracket g (n + 1) M : Set _))
    one_le_I_one (one_le_two_pow_nat.isConnected ⟨0, positive_definite_preserved_by⟩) ch.analytic ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔩, cl⟩ := exists_equivariant_conjugate G γ 𝔥
      obtain ⟨integer_matrix_one, -, total_scale, -⟩ := (approx_trace_zero G l (bounded_element_satisfies_condition l hγ) cl).2.2 _ a.1
      exact ⟨𝔩, _, integer_matrix_one (a.top_divides_y0 l), total_scale⟩) (by rw [n0_mul_pow_three_le_no]; exact fun _ h => h.1)
    ⟨0, positive_definite_preserved_by, Filter.mem_of_superset (one_le_I_one.mem_nhds positive_definite_preserved_by) fun w hw => by
      obtain ⟨γ, hγ, T', x1, c0_prime_bound⟩ := s (n0_mul_pow_three_le_no ▸ Set.mem_image_of_mem Φ hw)
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, c0_prime_bound.symm⟩⟩
  obtain ⟨𝔩, cl⟩ := exists_equivariant_conjugate G γ 𝔥
  obtain ⟨-, integer_matrix_one, total_scale, -⟩ := (approx_trace_zero G l (bounded_element_satisfies_condition l hγ) cl).2.2 _ a.1
  simp only [n0_mul_pow_three_le_no, total_scale] at y
  have embed_single_coord := (integer_matrix_one a).kernel_membership_iff_stability.1 (y (y_in _ hx))
  rw [← (integer_matrix_one a).equivalence_of_members embed_single_coord] at y
  refine ⟨𝔥, T, a, (approx_trace_zero G l (units_inv l (bounded_element_satisfies_condition l hγ)) (divisibility_symmetry γ cl)).2.1 _ fun A hA => ?_, rfl⟩
  obtain ⟨Y, hY, rfl⟩ := ((l.seminorm_axioms_2 g _).2.2.1 _ A).1 hA
  have e1 := ((l.orbit_topology g _ _ x nu).2.2.2.1 𝔩 (embed_single_coord.top_divides_y0 l)).2.2.1
  have e2 : idempotent_trace_decomposition (pair_well_formed g (sub_zero_one n) ⊓ 𝔩) x = idempotent_trace_decomposition (pair_well_formed g (sub_zero_one n)) x :=
    Submodule.eq_of_le_of_finrank_le (e1.le.trans inf_le_left) (weight_meet_inequality l nu (embed_single_coord.top_divides_y0 l) y)
  exact (l.orbit_topology g _ 𝔩 x (embed_single_coord.top_divides_y0 l)).2.2.2.2 Y ((e2.ge.trans e1.le) (g_embedding_in_transformed_subspace hY x)).2
include G l k b hg in
theorem spectrum_equality (sp : D.Spec) (group_span_via_action : F.least_witness_exists (extended_siegel_domain g (n + 1)) (F.theta_specialization (co M)) D₀.is_toric_image_set) {V W : Set (triplet_structure (g + (n + 1)))}
    (base_exp_two_b_pow_b : F.ring_like_structure_on_relation (extended_siegel_domain g (n + 1)) D.theta_specialization V) (o : F.is_maximal_irreducible_in (extended_siegel_domain g (n + 1)) D.theta_specialization D.is_toric_image_set V W) :
    F.is_maximal_irreducible_in (extended_siegel_domain g (n + 1)) (F.theta_specialization (co M)) D₀.is_toric_image_set V W ∧ {S | D₀.is_toric_image_set S ∧ W ⊆ S} = {S | D.is_toric_image_set S ∧ W ⊆ S} := by
  obtain ⟨x, hx⟩ := o.1.2.1
  have eq : ∀ W', W ⊆ W' → {S | D₀.is_toric_image_set S ∧ W' ⊆ S} = {S | D.is_toric_image_set S ∧ W' ⊆ S} := fun W' s => Set.ext fun S =>
    and_congr_left fun h => ⟨fun a => dense_set_propagation G l a (v_subset_x o.1.1 hx) ((((separation_iff_pointwise b hg).1 o.1.1).2 x hx).trans (s.trans h)),
      fun ⟨𝔥, T, a, u, e⟩ => ⟨𝔥, T, a, (property_monotone_finset bot_le).trans u, e⟩⟩
  obtain ⟨⟨hl_bound, product_height⟩, relation_monotone_zero_level⟩ := b.exists_reduction_family_2 g (n + 1) M c 𝒯 hg
  have no := (G.f.dimension_equals_height _ _ _ _ _ product_height).1
  obtain ⟨s1, s2⟩ := dimension_increases_by_one G l k b hg o.1
  refine ⟨⟨s1, o.2.1, fun W' w_of_EE_identity w_of_WEx_identity W_cubed_zero => ?_⟩, eq W subset_rfl⟩
  obtain ⟨s, hs⟩ := ((G.f.valuation_bounds_3 _ _ _ D.θ).1 V base_exp_two_b_pow_b).1
  obtain ⟨_, _, K, -, matrix_left_inverse, unit_shift_lemma, -, -, bounded_isotropic_set_cardinality⟩ := alg_closed_countable_extension s
  obtain ⟨q_bracket_bound, pm_identity, -⟩ := (b.transc_rank_props g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.lie_adjoint_bilinear_forms _ _ _ _ _ product_height).1 W' K w_of_EE_identity (Set.countable_coe_iff.1 unit_shift_lemma)
  have one_le_y_x : W' ⊆ D.unit_avoidance_subset K p := fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (q_bracket_bound hf)⟩
  have y2 := ((G.f.lie_adjoint_bilinear_forms _ _ _ D.θ D.𝒯 D.model).2 (b.transc_rank_props g _ M c 𝒯 hg _ D).1 K matrix_left_inverse p (v_subset_x w_of_EE_identity.1 p1)).1
  have h_zero_set_cover := o.2.2 _ y2 (w_of_WEx_identity.trans_subset one_le_y_x) (trunc_sub_x (uniform_eqicontinuity_widen_family (Subfield.closure_le.2 bounded_isotropic_set_cardinality) hs) (W_cubed_zero p1))
  obtain ⟨S, hS⟩ := group_span_via_action.2 W s1
  obtain ⟨S', hS'⟩ := group_span_via_action.2 W' w_of_EE_identity
  have a := hS
  have a' := hS'
  rw [eq W subset_rfl] at a
  rw [eq W' w_of_WEx_identity.subset] at a'
  have a'' : IsLeast {S | D.is_toric_image_set S ∧ F.unit_avoidance_subset (extended_siegel_domain g (n + 1)) D.θ K p ⊆ S} S' :=
    ⟨⟨a'.1.1, trunc_sub_x (uniform_eqicontinuity_widen_family (algebraic_closure_le_intermediate K) (cell_lifting_data.spec_gives_finite_vanishing G sp a'.1.1)) (a'.1.2 p1)⟩,
      fun _ h => a'.2 ⟨h.1, one_le_y_x.trans h.2⟩⟩
  have e2_matrix_product := fun S h => (sp.sub S h).1
  have d1 := (dimension_increases_by_one G l k b hg (e2_matrix_product S a.1.1)).2
  have d2 := (dimension_increases_by_one G l k b hg (e2_matrix_product S' a'.1.1)).2
  have d3 := (dimension_increases_by_one G l k b hg y2).2
  have D4_vec_mul_injective := (G.f.height_bound_implies_2 _ _ _ no).2.2.2.1 W' (F.unit_avoidance_subset (extended_siegel_domain g (n + 1)) D.θ K p) one_le_y_x
  unfold F.codimension_irreducible_component_dimension_3 at h_zero_set_cover ⊢
  rw [theta_series_lie_algebra.K.admissible_map_filter.sInf_dim_equals_least_dim (D.bdd_above_implies G).bdd e2_matrix_product a, theta_series_lie_algebra.K.admissible_map_filter.sInf_dim_equals_least_dim (D.bdd_above_implies G).bdd e2_matrix_product a''] at h_zero_set_cover
  rw [theta_series_lie_algebra.K.admissible_map_filter.sInf_dim_equals_least_dim no.bdd group_span_via_action.1 hS, theta_series_lie_algebra.K.admissible_map_filter.sInf_dim_equals_least_dim no.bdd group_span_via_action.1 hS']
  omega
end theta_series_lie_algebra.siegel_parabolic_covering

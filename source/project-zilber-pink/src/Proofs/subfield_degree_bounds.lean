import Proofs.inductive_fiber_predicates
import Proofs.subfield_degree_bounds_2

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace automorphic_transfer_framework.teichmuller_lifting_and_ramification
open almost_complex_lattice_automorphic augmented_filter_structure Filter Topology MvPolynomial Matrix Metric
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (theta_specialization homogeneous_poly_eval_set_irreducible_component_dimension_3 presentation_data_descent_data_frobenius_lifting unit_avoidance_subset proportional_entries_from)
open theta_series_lie_algebra (co extended_siegel_domain main_structural_conditions_theta_series_lie_algebra)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {h_homogeneous_6 : Finset (Finset (matrix_quadratic_form_bounds.separating_model_data g M))} {l : B.L r} {x z : B.P r}
theorem _root_.diophantine_height_bound.main_result_99 {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) (l1 : dimension_and_lattice_properties) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (q : diophantine_height_bound.rank_comparison_and_fiber_condition infinite_place_coefficient_data) (cast_to_complex : diophantine_height_bound.def_zariski_dense_subset infinite_place_coefficient_data) (equiv_gamma_in_lie_algebra : diophantine_height_bound.lie_algebra_zariski_closure infinite_place_coefficient_data) : diophantine_height_bound.countable_subfield_rank_bound infinite_place_coefficient_data := fun g =>
  good_triples_height.holds_for_all_matrices.mono (good_triples_height.holds_for_all_matrices.tower_le_prod (lb.good g) (good_triples_height.holds_for_all_matrices.tower_le_prod (q g) (good_triples_height.holds_for_all_matrices.tower_le_prod (cast_to_complex g) (equiv_gamma_in_lie_algebra g))))
  fun M _ ⟨⟨c, h_homogeneous_6, hg⟩, q, cast_to_complex, equiv_gamma_in_lie_algebra⟩ r 𝔲 𝒟 ad_J_is_idempotent_cubed B κ _ θ 𝒯 s l x n => by
  have b := a.b.ps_val_galois g r M c h_homogeneous_6 hg
  obtain ⟨⟨b_element, monomial_to_poly⟩, q, -⟩ := q r 𝔲 𝒟 ad_J_is_idempotent_cubed B κ θ 𝒯 s
  obtain ⟨n', w', -⟩ := automorphic_transfer_framework.L.E_fiber_correspondence a d n
  have hW := (((l1 g r B).2 l x).2 n).2.1
  have : Countable (sq_matrix B.E.n ℤ) := inferInstanceAs (Countable (Fin B.E.n → Fin B.E.n → ℤ))
  have : Countable (gl_int B.E.n) := Units.val_injective.countable
  refine rank_bounded_by_card a.G a.k monomial_to_poly hW (fun η : B.E.tag_of 3 => {z | z.1 ∈ theta_series_lie_algebra.shifted_set l.1 x.1 ∧ B.shifted_value z ∈ multiplicative_action_instance η.1 '' B.E.shifted_set (automorphic_transfer_framework.L.p_lifts_to_ring l) (B.shifted_value x)})
    (fun η => ?_) fun z hz => ?_
  · obtain ⟨t1, t2, sum_bounded_by_next_growth⟩ := almost_complex_lattice_automorphic.bounded_lattice_approximation.transpose_2 y.lv y.action_preserves_subspace_and_rank (((y.lv B.E 3).1 η.1).1 η.2).1 n'
    by_cases ne : ∃ p : B.P r, p.1 ∈ theta_series_lie_algebra.shifted_set l.1 x.1 ∧ B.shifted_value p ∈ multiplicative_action_instance η.1 '' B.E.shifted_set (automorphic_transfer_framework.L.p_lifts_to_ring l) (B.shifted_value x)
    swap
    · exact ⟨0, Nat.zero_le _, ∅, fun _ => x, fun z h => (ne ⟨z, h⟩).elim, fun _ h => h.elim⟩
    obtain ⟨p, p1, p2⟩ := ne
    replace p2 := t2.le p2
    obtain ⟨u1, double_submodule_via_product, -⟩ := (a.l.orbit_topology g r _ _ n.1).2.1 _ p1
    obtain ⟨v1, v2⟩ := (y.galois_gl_finite_fiber_3 _ _ _ t1).1 _ p2
    have p_is_nonunit : compatible_tau_lie (B := B) (l.1, (automorphic_transfer_framework.L.p_lifts_to_ring l).map (int_vec_to_rat η.1).mulVecLin) p := ⟨u1, v1⟩
    obtain ⟨⟨Ω, Φ, op, -, -, -, im, analytic, -⟩, -⟩ := choice_q_H_pi_bound g r B _ p p_is_nonunit
    refine ⟨_, ?_, Ω, Φ, fun z h => im.ge ⟨double_submodule_via_product.ge h.1, (almost_complex_lattice_automorphic.bounded_lattice_approximation.equivalence_of_members p2.2).ge (t2.le h.2)⟩, fun w hw => pair_theta_composition_analytic a y s (analytic w hw)
      ((op.eventually_mem hw).mono fun w u => (((l1 g r B).2 _ p).2 p_is_nonunit).2.1 (im.le ⟨w, u, rfl⟩))⟩
    exact (automorphic_transfer_framework.L.rank_formula_two_times_dim a p_is_nonunit.1.2.1).le.trans ((add_le_add (automorphic_transfer_framework.L.constant_on_fiber_coproduct_maps_and_lie_subalgebra_structure a n.1 p1).le
      ((automorphic_transfer_framework.L.lie_ideal_monotone inf_le_left).trans (v2.trans sum_bounded_by_next_growth).le)).trans (automorphic_transfer_framework.L.rank_formula_two_times_dim a n.1.2.1).ge)
  obtain ⟨T, hT, e⟩ := equiv_gamma_in_lie_algebra r l.1 x.1 n.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.model.ne _ hz.1.2)
  obtain ⟨γ, u, T', h', e'⟩ := (Set.ext_iff.1 e z.1).2 ⟨hz.1.1, fun f hf => by
    obtain ⟨k, P, p, -, rfl⟩ := hT hf
    have ev : ∀ w : B.P r, eval (slice_by_index (co M) θ w) (rename (·, i) P) = θ w.2 i ^ k * eval (co M w.1) P := fun w => by
      rw [eval_rename, ← theta_series_lie_algebra.hom_preserves_smul p]
      exact congrArg (eval · P) (funext fun _ => mul_comm _ _)
    have := hz.2 _ ⟨k, rename (·, i) P, p.rename_isHomogeneous, fun _ => trivial, rfl⟩ fun w hw => (ev w).trans
      (mul_eq_zero_of_right _ (((Set.ext_iff.1 e w.1).1 ⟨1, one_mem _, _, hw.1, (theta_series_lie_algebra.gl_rep_one _).symm⟩).2 _ hf))
    exact (mul_eq_zero.1 ((ev z).symm.trans this)).resolve_left (pow_ne_zero _ hi)⟩
  have smul_zero_is_zero : valid_params_probabilistic_independence_bounds (slice_by_index (co M) θ ((T', z.2) : B.P r)) (slice_by_index (co M) θ z) :=
    pair_relation_from_components (by rw [e']; exact ((b.mem γ).1 u).2 _ h'.1) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨_, ϑ, 𝒱, s'⟩ := y.base B.E 3 three_pos dvd_rfl
  obtain ⟨-, η, hη, v, boolean_component_weight, e⟩ := vanishing_closure_subset_of_superset (((q ⊤).1 _).1 (cast_to_complex r 𝔲 𝒟 ad_J_is_idempotent_cubed B κ θ 𝒯 s _ ((y.weight_ker_subgroup B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _).1
    (y.alg B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _ _ n').1.1))).1 (fun w hw => ⟨hW hw, almost_complex_lattice_automorphic.bounded_lattice_approximation.subset_of_saturation _ _ (w' w hw)⟩)
    (vanishing_closure_equivalence_closed hz (y := (T', z.2)) ⟨h'.1, hz.1.2⟩ (frac_ring_poly_relation_is_symmetric smul_zero_is_zero))
  exact ⟨⟨η, hη⟩, _, ⟨h', v, boolean_component_weight, e.symm⟩, smul_zero_is_zero⟩
theorem _root_.diophantine_height_bound.secondary_result {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (max_bound_bounded_arithmetic_instances_3_2 : diophantine_height_bound.property_existence_and_separation infinite_place_coefficient_data) : diophantine_height_bound.def_main_implication_chain infinite_place_coefficient_data := fun t l1 choice_q_H_pi_bound q lc standard_derivative_on_ratfunc g =>
  good_triples_height.holds_for_all_matrices.mono (good_triples_height.holds_for_all_matrices.tower_le_prod (lb.good g) (good_triples_height.holds_for_all_matrices.tower_le_prod (max_bound_bounded_arithmetic_instances_3_2 g) (good_triples_height.holds_for_all_matrices.tower_le_prod (q g) (standard_derivative_on_ratfunc g))))
  fun M m0 ⟨⟨c, h_homogeneous_6, hg⟩, max_bound_bounded_arithmetic_instances_3_2, q, standard_derivative_on_ratfunc⟩ r 𝔲 𝒟 ad_J_is_idempotent_cubed B κ _ θ 𝒯 s l x n u => by
  have b := a.b.ps_val_galois g r M c h_homogeneous_6 hg
  obtain ⟨⟨h_main_conditions, h_exists_13⟩, -⟩ := max_bound_bounded_arithmetic_instances_3_2 r 𝔲 𝒟 ad_J_is_idempotent_cubed B κ θ 𝒯 s
  obtain ⟨⟨b_element, monomial_to_poly⟩, q, -⟩ := q r 𝔲 𝒟 ad_J_is_idempotent_cubed B κ θ 𝒯 s
  obtain ⟨K₀, c₀, r₀⟩ := standard_derivative_on_ratfunc r 𝔲 𝒟 ad_J_is_idempotent_cubed B κ θ 𝒯 s l x n
  obtain ⟨⟨Ω, Φ, op, matrix_map_subtype, z, -, im, analytic, inj, -⟩, -⟩ := choice_q_H_pi_bound g r B l x n
  obtain ⟨-, hW, w_of_EE_identity, -⟩ := ((l1 g r B).2 l x).2 n
  have block_extract_lower_right : Φ '' Ω ⊆ B.X r := im.le.trans hW
  have set_def : augmented_filter_structure.jet_universe_contains_special_set M (shifted_set l x) ⊆ B.X r := by
    rintro _ ⟨γ, u, δ, v, w, hw, rfl⟩
    obtain ⟨l', n', e, -⟩ := exists_lifting_with_bound_preservation a y t ad_J_is_idempotent_cubed u v n
    exact (((l1 g r B).2 _ _).2 n').2.1 (e.le ⟨w, hw, rfl⟩)
  have F := local_data_update a.G a.k monomial_to_poly hW op matrix_map_subtype z im
    (fun w hw => pair_theta_composition_analytic a y s (analytic w hw) ((op.eventually_mem hw).mono fun w u => block_extract_lower_right ⟨w, u, rfl⟩))
    (fun w hw => derivative_injectivity a y b s op block_extract_lower_right analytic hw (inj w hw)) fun p hp c h0 hy => by
      obtain ⟨K, s1, s2, ev⟩ := coannihilator_map_to_series y b s m0 ad_J_is_idempotent_cubed hp h0
      obtain ⟨q, hq, q0, e⟩ := zmod_char_group_homomorphism (annihilator_is_zero a y t lc m0 ad_J_is_idempotent_cubed n s1 s2) (fun _ h => monomial_to_poly.ne _ (s1 h.2))
        (fun c => (continuous_on_theta_evaluation a y s c).mono fun _ h => s1 h.2) (ev.mono fun u h z hz z0 e => by
          obtain ⟨p, k, o, o'⟩ := hull_pairwise_connection a s1 (h z (hW hz) z0 e)
          exact ⟨p, ⟨orbit_map_monotone (Set.singleton_subset_iff.2 hz) o, k⟩, (inst_mem_setOf b s (s1 k) (hW hz)).2 o'⟩) hy
      obtain ⟨w, hw, -, o⟩ := hull_pairwise_connection a hW hq.1
      exact ⟨w, hw, relation_trans_bounded_dependence_structure ((inst_mem_setOf b s (hW hw) (s1 hq.2)).2 o) (theta_ratio_equality q0 h0 e)⟩
  obtain ⟨e2_matrix_product, fl, -⟩ := F K₀ c₀ r₀
  have e : integer_cast_bound_at_level (B.X r) (slice_by_index (co M) θ) (shifted_set l x) = augmented_filter_structure.jet_universe_contains_special_set M (shifted_set l x) := Set.Subset.antisymm
    (fun p hp => by
      obtain ⟨w, hw, o⟩ := fl p hp
      exact orbit_map_monotone (Set.singleton_subset_iff.2 hw) ((inst_mem_setOf b s (hW hw) hp.1).1 o)) fun p hp => by
      obtain ⟨w, hw, -, o⟩ := hull_pairwise_connection a hW hp
      exact vanishing_closure_equivalence_closed ⟨hW hw, fun _ _ h => h w hw⟩ (set_def hp) ((inst_mem_setOf b s (hW hw) (set_def hp)).2 o)
  rw [e] at e2_matrix_product
  have un : ∀ (l' : B.L r) p, theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ l'.1 → shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) p ⊆ shifted_set l' p := fun _ _ h _ v =>
    ⟨theta_series_lie_algebra.lie_ideal_kernel_subset h _ v.1, automorphic_transfer_framework.L.lie_ideal_kernel_subset bot_le v.2⟩
  have h_irred_component : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) (augmented_filter_structure.jet_universe_contains_special_set M (shifted_set l x)) := ⟨((q ⊤).1 _).2 ⟨e2_matrix_product.1, by
    rintro _ ⟨γ, u', δ, v, w, hw, rfl⟩
    obtain ⟨l', -, e', h⟩ := exists_lifting_with_bound_preservation a y t ad_J_is_idempotent_cubed u' v (w_of_EE_identity w hw).1
    refine (un l' _ (h _ u)).trans (e'.ge.trans ?_)
    rintro _ ⟨w', hw', rfl⟩
    exact ⟨γ, u', δ, v, w', (w_of_EE_identity w hw).2.1.le hw', rfl⟩⟩, e2_matrix_product.2.1,
    fun Y Z h h' => e2_matrix_product.2.2 Y Z (((q ⊤).1 _).1 h).1 (((q ⊤).1 _).1 h').1⟩
  refine ⟨h_irred_component, ?_⟩
  obtain ⟨S, cS, d⟩ := dimension_from_countable_subfield a.G a.k h_exists_13 h_irred_component
  obtain ⟨-, -, p, hp, sub, ad_scaling_real_extended⟩ := F _ (finsupp_of_tuple (cS.union (Set.countable_coe_iff.1 c₀))) fun z hz =>
    ((a.k.hRK _ _ K₀ _ _ (monomial_to_poly.ne z (hW hz)) (monomial_to_poly.ne z (hW hz))).2.2.2 _ fun t h => Subfield.subset_closure (.inr h)).1.trans (r₀ z hz)
  exact (congrArg (· + _) (d _ (fun t h => Subfield.subset_closure (.inl h)) p (element_in_closure hp)
    (Set.Subset.trans (e.ge.trans (vanishing_closure_subset_of_superset (theta_series_lie_algebra.uniform_eqicontinuity_widen_family (Set.subset_univ _) (theta_series_lie_algebra.fiber_is_in_equivalence_class _ _ _ _)) sub))
      (theta_series_lie_algebra.trunc_sub_x (((q _).1 _).1 (theta_series_lie_algebra.fiber_is_in_equivalence_class _ _ _ _)).1 (theta_series_lie_algebra.element_in_own_fiber _ _ (hW hp)))))).trans
    ((((q _).2 p (hW hp)).2.2 (((un l p u).trans (w_of_EE_identity p hp).2.1.le).trans sub)).symm.trans ad_scaling_real_extended)
theorem _root_.diophantine_height_bound.auxiliary_property_subfield_degree_bounds {infinite_place_coefficient_data : ℕ} (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (t : local_contractibility) (l1 : dimension_and_lattice_properties) (max_bound_bounded_arithmetic_instances_3_2 : diophantine_height_bound.property_existence_and_separation infinite_place_coefficient_data) (al : diophantine_height_bound.property_dimension_bound infinite_place_coefficient_data) : diophantine_height_bound.countable_cover_property infinite_place_coefficient_data := fun g =>
  good_triples_height.holds_for_all_matrices.mono (good_triples_height.holds_for_all_matrices.tower_le_prod (max_bound_bounded_arithmetic_instances_3_2 g) (al g)) fun M _ ⟨max_bound_bounded_arithmetic_instances_3_2, al⟩ r 𝔲 𝒟 ad_J_is_idempotent_cubed B κ _ θ 𝒯 s => by
  obtain ⟨⟨h_main_conditions, monomial_to_poly⟩, -⟩ := max_bound_bounded_arithmetic_instances_3_2 r 𝔲 𝒟 ad_J_is_idempotent_cubed B κ θ 𝒯 s
  have e2_matrix_product : ∀ S, exists_bounded_solution_with_divisibility M 𝔲 S → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) S := by
    rintro _ ⟨l, x, n, u, rfl⟩
    exact (al r 𝔲 𝒟 ad_J_is_idempotent_cubed B κ θ 𝒯 s l x n u).1
  refine ⟨⟨e2_matrix_product, fun W w => ?_⟩, fun W 𝒞 w => almost_complex_lattice_automorphic.bounded_lattice_approximation.symmetric_matrix_counting_union a.G.f.lie_adjoint_bilinear_forms monomial_to_poly w⟩
  have slice_by_bool : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.orbit_stabilizer_axioms_2 g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, sigma_mem_W_iff⟩, inverse_right_mul_eq_one⟩ := (a.G.f.dimension_equals_height _ _ _ _ _ monomial_to_poly).1.wf {S | exists_bounded_solution_with_divisibility M 𝔲 S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (slice_by_bool h₁).1).1.top_divides_y0 a.l, automorphic_transfer_framework.L.maps_into_E_X (slice_by_bool h₁), fun _ _ _ _ => trivial, fun _ _ => almost_complex_lattice_automorphic.L.mem_real_span_top⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 𝔲 𝒟.symm x₁ (slice_by_bool h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => element_in_closure ⟨(p2 _ (slice_by_bool h₁).1).2.1.ge (slice_by_bool h).1, automorphic_transfer_framework.L.maps_into_E_X (slice_by_bool h), almost_complex_lattice_automorphic.L.mem_real_span_top⟩⟩ fun S h => (e2_matrix_product S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, sigma_mem_W_iff⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, h_mem_set_4⟩
  have : Countable (sq_matrix B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (gl_int B.D.n) := Units.val_injective.countable
  have : Countable (matrix_quadratic_form_bounds.matrix_over (g + r) ℤ) := inferInstanceAs (Countable (matrix_quadratic_form_bounds.fin_g_coproduct (g + r) → matrix_quadratic_form_bounds.fin_g_coproduct (g + r) → ℤ))
  have : Countable (matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)) := Subtype.countable
  have span_of_bilinear_pair := (((l1 g r B).2 l x).2 n).2.1
  have span_of_pair := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : theta_series_lie_algebra.star_preserves_lie_bracket g r M × B.D.tag_of M, (shifted_set l x ∩ map_submodule_by_linear p.1.1 p.2.1 '' shifted_set k z).Nonempty →
      exists_bounded_solution_with_divisibility M 𝔲 (augmented_filter_structure.jet_universe_contains_special_set M (shifted_set l x ∩ map_submodule_by_linear p.1.1 p.2.1 '' shifted_set k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, psi_alpha⟩ := exists_lifting_with_bound_preservation a y t ad_J_is_idempotent_cubed p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨bound_iterated, k_leq_R_bound, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := automorphic_transfer_framework.L.inf_fiber_intersection a a1 bound_iterated
    exact ⟨_, v, c1, le_inf u (psi_alpha _ u'), by rw [c2, a2, k_leq_R_bound, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := almost_complex_lattice_automorphic.bounded_lattice_approximation.symmetric_matrix_counting_union a.G.f.lie_adjoint_bilinear_forms monomial_to_poly w ((Set.to_countable
    {p : theta_series_lie_algebra.star_preserves_lie_bracket g r M × B.D.tag_of M | (shifted_set l x ∩ map_submodule_by_linear p.1.1 p.2.1 '' shifted_set k z).Nonempty}).image
      fun p => augmented_filter_structure.jet_universe_contains_special_set M (shifted_set l x ∩ map_submodule_by_linear p.1.1 p.2.1 '' shifted_set k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (e2_matrix_product _ (key p hp)).1) fun v boolean_component_weight => by
    obtain ⟨p, hp, o, o'⟩ := hull_pairwise_connection a span_of_bilinear_pair (sigma_mem_W_iff boolean_component_weight)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := hull_idempotent_subset a span_of_pair (orbit_map_monotone (Set.singleton_subset_iff.2 (h_mem_set_4 boolean_component_weight)) o)
    have m : p ∈ shifted_set l x ∩ map_submodule_by_linear γ δ '' shifted_set k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, orbit_map_monotone (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (inverse_right_mul_eq_one ⟨key p hp, c⟩ (orbit_map_monotone Set.inter_subset_left)) ((orbit_map_monotone ?_).trans (hull_idempotent_subset a span_of_pair))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
end automorphic_transfer_framework.teichmuller_lifting_and_ramification
end

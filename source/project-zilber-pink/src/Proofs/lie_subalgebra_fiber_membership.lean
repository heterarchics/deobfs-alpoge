import Proofs.coroot_subspace_invariance
import Proofs.ultrafilter_limit_countable
import Proofs.coprod_block_matrix
import Proofs.analytic_perturbation_properties

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.L augmented_filter_structure matrix_quadratic_form_bounds.F Module Matrix Metric Filter Topology
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open theta_series_lie_algebra (chain_threshold_structure.mono chain_threshold_structure.tower_le_prod)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}

theorem orbit_under_symmetric_subspace (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (from_a : submodule_correspondence_property) (witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) x ↔ z.1 ∈ theta_series_lie_algebra.shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  have nu := (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ h.1).2.2.2.2.2 𝔲 witt_trunc_lift).2.1
  have index_three : p_is_unit B (theta_series_lie_algebra.pair_well_formed g 𝔲) ≤ ⊥ := fun c hc => B.pi_single_one_degree_bound.1 (((LieSubalgebra.mem_bot _).1
    (map_le_self_coproduct_maps_and_lie_subalgebra_structure a (project_lie_subalgebra_monotone ((bounded_and_property a nu.2.1).1.trans eq_bottom_of.le) hc))).trans (map_zero _).symm)
  have g_inverse_lipschitz := sub_eq_zero.1 (orbit_closure_of_bot.le (real_span_mono.2 index_three ((split_pi_fiber (B := B) a from_a nu).2.2 _ w).2))
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (coprod_map_apply_inr i).symm.trans ((congrFun (sub_eq_zero.1 (orbit_closure_of_bot.le u.2)) _).trans (coprod_map_apply_inr i))
  · rw [show B.shifted_value z = B.shifted_value x from congrArg₂ (transfer_structure_congruence.probability_x B.e) g_inverse_lipschitz e]; exact ⟨maps_into_E_X h, by simp⟩
theorem bot_le_lie_ideal (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (𝔩 : matrix_quadratic_form_bounds.Lie (g + r)) : theta_series_lie_algebra.pair_well_formed g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, u, rfl⟩
  rw [show S = 0 from u]; simp)
theorem brumerkraemer_bound (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (from_a : submodule_correspondence_property) (weighted_matrix_sum : rank_comparison_and_fiber_condition) (al : property_dimension_bound) : base_property_quantifier fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, compatible_tau_lie l x →
    is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (jet_universe_contains_special_set M (shifted_set l x)) ∧ dim (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (jet_universe_contains_special_set M (shifted_set l x)) = product_height l x := fun g =>
  chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (weighted_matrix_sum g) (al g)) (a.b.sym_sub_nonempty g)) fun M _ ⟨⟨weighted_matrix_sum, al⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b l x n => by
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
open MvPolynomial in
theorem finite_index_covering_point (G : theta_series_lie_algebra.composite_prop_bundle) (k : theta_series_lie_algebra.transcendence_rank_axioms_bundle) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : presentation_data_descent_data_frobenius_lifting X θ 𝒯) :
    ∃ t : Finset ℂ, ∀ K : Subfield ℂ, IsAlgClosed K → ↑t ⊆ (K : Set ℂ) → ∀ p ∈ X, is_irreducible_component_irreducible_component_dimension_3 X (theta_specialization θ) (unit_avoidance_subset X θ K p) ∧
      dim X (theta_specialization θ) (unit_avoidance_subset X θ K p) = theta_series_lie_algebra.rank_in_subset K (θ p) := by
  classical
  choose s hs using fun c => IsNoetherian.noetherian (affine_substitution θ c X)
  refine ⟨Finset.univ.biUnion fun c => (s c).biUnion fun P => P.support.image fun j => P.coeff j, fun K hK ht p hp => ?_⟩
  have n := m.ne p hp
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨p1, p2, two_pow_le_ack_three⟩ := G.f.valuation_subring_transfer_5 κ K (proportional_entries_from θ c p)
  have ev : ∀ j (F : MvPolynomial κ ℂ), F.IsHomogeneous j → (eval (proportional_entries_from θ c p) F = 0 ↔ eval (θ p) F = 0) := fun j F h => by
    rw [theta_series_lie_algebra.is_rat_int_smul, theta_series_lie_algebra.hom_preserves_smul h, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hc))]
  have e : integer_bounded_by_99 X θ (coefficient_vanishing_ideal K (proportional_entries_from θ c p)) = unit_avoidance_subset X θ K p := Set.ext fun τ => and_congr_right fun _ =>
    ⟨fun h => by rintro _ ⟨j, F, a, b, rfl⟩ z; exact h F (Ideal.subset_span ⟨b, (ev j F a).2 z⟩) j a, fun h Q a j b =>
      Submodule.span_induction (p := fun Q _ => eval (θ τ) Q = 0) (fun F u => h _ ⟨j, F, u.1, u.2.1, rfl⟩ ((ev j F u.1).1 u.2.2)) (map_zero _)
        (fun _ _ _ _ a b => by rw [map_add, a, b, add_zero]) (fun c _ _ a => by rw [smul_eval, a, mul_zero]) (p2 Q a j b)⟩
  obtain ⟨T, t1, t2⟩ := m.Z_F_family p hp
  obtain ⟨q_bracket_bound, pm_identity⟩ := (((G.f.clifford_identities _ _ X θ 𝒯 m).2 c).2 (coefficient_vanishing_ideal K (proportional_entries_from θ c p)) ((hs c).ge.trans (Submodule.span_mono fun P u =>
    ⟨fun j => (em (P.coeff j = 0)).elim (fun z => z ▸ K.zero_mem) fun z => ht (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image]
        exact ⟨c, by simp, P, u, j, mem_support_iff.2 z, rfl⟩),
      (hs c).le (Submodule.subset_span u) _ ⟨p, ⟨hp, hc⟩, rfl⟩⟩))).2 (p1 hK) ⟨T, t1, fun u => by
    have : eval (proportional_entries_from θ c p) (∏ i ∈ T, MvPolynomial.X i) = 0 :=
      (show coefficient_vanishing_ideal K (proportional_entries_from θ c p) ≤ RingHom.ker (eval _) from Ideal.span_le.2 fun P h => h.2) u
    simp only [map_prod, eval_X, proportional_entries_from] at this
    exact Finset.prod_ne_zero_iff.2 (fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 t2 i hi) hc) this⟩
  rw [e] at q_bracket_bound pm_identity
  refine ⟨q_bracket_bound, eq_of_forall_le_iff fun j => ?_⟩
  rw [(G.f.dimension_equals_height _ _ X θ 𝒯 m).2 _ c q_bracket_bound ⟨p, theta_series_lie_algebra.element_in_own_fiber _ _ hp, hc⟩, pm_identity, (G.f.smoothness_lifted_2 _ _ (p1 hK)).1, (k.hRK _ _ K _ _ n n).1 c hc]
  exact exists_congr fun i => two_pow_le_ack_three j i

theorem final_finiteness_result (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (from_a : submodule_correspondence_property) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (monomial_to_poly : property_existence_and_separation) : main_convergence_implication := by
  classical
  intro trace_nonneg_from_posdef l1 m_divisible_by_three weighted_matrix_sum al w_is_grade_zero ge g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (weighted_matrix_sum g) (al g)) (chain_threshold_structure.tower_le_prod (w_is_grade_zero g) (ge g))) (chain_threshold_structure.tower_le_prod (monomial_to_poly g) (brumerkraemer_bound a from_a weighted_matrix_sum al g))) ?_
  rintro M M0 ⟨⟨⟨weighted_matrix_sum, al⟩, w_is_grade_zero, ge⟩, monomial_to_poly, a0⟩ r 𝔲 𝒟 h3 B κ _ θ 𝒯 b V hV
  obtain ⟨⟨h_homogeneous_6, m₀⟩, weighted_matrix_sum, -⟩ := weighted_matrix_sum r 𝔲 𝒟 h3 B κ θ 𝒯 b
  obtain ⟨⟨h_main_conditions, m₁⟩, sep⟩ := monomial_to_poly r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace al := al r 𝔲 𝒟 h3 B κ θ 𝒯 b
  replace a0 := a0 r 𝔲 𝒟 h3 B κ θ 𝒯 b
  have n₀ := (a.G.f.dimension_equals_height _ _ _ _ _ m₀).1
  have n₁ := (a.G.f.dimension_equals_height _ _ _ _ _ m₁).1
  obtain ⟨-, cp, valuation_bound_8, h_third_2, -⟩ := a.G.f.height_bound_implies_2 _ _ _ n₀
  obtain ⟨int, -, -, int_bound_2, st⟩ := a.G.f.height_bound_implies_2 _ _ _ n₁
  obtain ⟨t₀, g₀⟩ := finite_index_covering_point a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := finite_index_covering_point a.G a.k m₁
  have fd : ∀ Y, ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) Y → ∃ K : Subfield ℂ, (K : Set ℂ).Countable ∧ ring_like_structure_on_relation (B.X r) (homogeneous_poly_eval_set_irreducible_component_dimension_3 (slice_by_index 𝒟.θ θ) K) Y ∧
      IsAlgClosed K ∧ ↑t₀ ⊆ (K : Set ℂ) ∧ ↑t₁ ⊆ (K : Set ℂ) := fun Y h => by
    obtain ⟨s, c⟩ := ((a.G.f.valuation_bounds_3 _ _ _ _).1 Y h).1
    obtain ⟨_, _, K, -, matrix_left_inverse, unit_shift_lemma, -, -, bounded_isotropic_set_cardinality⟩ := theta_series_lie_algebra.alg_closed_countable_extension (s ∪ (t₀ ∪ t₁))
    simp only [Finset.coe_union, Set.union_subset_iff] at bounded_isotropic_set_cardinality
    exact ⟨K, Set.countable_coe_iff.1 unit_shift_lemma, theta_series_lie_algebra.uniform_eqicontinuity_widen_family (Subfield.closure_le.2 bounded_isotropic_set_cardinality.1) c, matrix_left_inverse, bounded_isotropic_set_cardinality.2⟩
  have du : ∀ W Y, is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) W → ring_like_structure_on_relation (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) Y → W ⊆ Y → ∃ W',
      is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) W' ∧ W ⊆ W' ∧ W' ⊆ Y ∧
        dim (B.X r) (theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) W ≤ dim (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) W' + finrank ℚ 𝔲 := fun W Y w y s => by
    obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ := fd Y y
    obtain ⟨q, q_bracket_bound, pm_identity⟩ := (a.G.f.lie_adjoint_bilinear_forms _ _ _ _ _ m₀).1 W K w matrix_right_inverse
    have hq := (pm_identity q_bracket_bound).1
    refine ⟨_, (g₁ K unit_shift_lemma K_difference_in_span q hq).1, pm_identity.trans (theta_series_lie_algebra.trunc_sub_x (((weighted_matrix_sum K).1 _).1 (theta_series_lie_algebra.fiber_is_in_equivalence_class _ _ _ q)).1 (theta_series_lie_algebra.element_in_own_fiber _ _ hq)), theta_series_lie_algebra.trunc_sub_x matrix_left_inverse (s q_bracket_bound), ?_⟩
    rw [(g₁ K unit_shift_lemma K_difference_in_span q hq).2]
    exact ((h_third_2 _ _ pm_identity).trans (g₀ K unit_shift_lemma pair_four_eq_neg_2 q hq).2.le).trans ((weighted_matrix_sum K).2 q hq).2.1
  have eq₁ : ∀ W W', is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) W → is_irreducible_component_irreducible_component_dimension_3 (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) W' → W ⊆ W' →
      dim (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) W' ≤ dim (B.X r) (theta_specialization (slice_by_index 𝒟.θ θ)) W → W = W' := fun W W' u v s d =>
    by_contra fun ne => absurd ((st W u).2 W' v (s.ssubset_of_ne ne)) (not_lt.2 d)
  obtain ⟨c1, c2⟩ := cp V (((weighted_matrix_sum ⊤).1 V).1 hV.1).1
  choose! 𝒰 u1 double_submodule_via_product using ge r 𝔲 𝒟 h3 B κ θ 𝒯 b
  refine ⟨_, c1.biUnion fun Y y => u1 Y y.1.1, fun W w => ?_⟩
  obtain ⟨Z₀, z₀⟩ := (w_is_grade_zero r 𝔲 𝒟 h3 B κ θ 𝒯 b).1.2 W w.1
  have d₀ := dimension_identity a.G.f.height_bound_implies_2 n₁ z₀
  obtain ⟨⟨l₀, y₀, integer_matrix_one, total_scale, rfl⟩, power_p_minus_one_in_closure⟩ := z₀.1
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ := fd W w.1.1
  obtain ⟨p, p1, p2⟩ := (a.G.f.lie_adjoint_bilinear_forms _ _ _ _ _ m₁).1 W K w.1 matrix_right_inverse
  have hp := (p2 p1).1
  have nu := fun x h => ((l1 g r B).1 𝔲 𝒟.symm x h).2.1
  obtain ⟨p', one_le_I_one, one_le_two_pow_nat⟩ := (a.G.f.lie_adjoint_bilinear_forms _ _ _ _ _ m₀).1 _ K (a0 _ p (nu p hp)).1 matrix_right_inverse
  have hp' := (one_le_two_pow_nat one_le_I_one).1
  have par := (sep p hp p' hp').2 one_le_I_one
  have positive_definite_preserved_by : shifted_set (theta_series_lie_algebra.pair_well_formed g 𝔲, ⊥) p' ⊆ unit_avoidance_subset (B.X r) (slice_by_index (theta_series_lie_algebra.co M) θ) K p' := fun z u => one_le_two_pow_nat (by
    have hz := (((l1 g r B).2 _ _).2 (nu p' hp')).2.1 u
    obtain ⟨s, s0, e⟩ := par
    obtain ⟨s', h_coefficient_update, e'⟩ := (sep p' hp' z hz).2 (element_in_closure u)
    exact (sep p hp z hz).1 ⟨s' * s, mul_ne_zero h_coefficient_update s0, by rw [e', e, mul_smul]⟩)
  obtain ⟨s₀, e₀⟩ := g₀ K unit_shift_lemma pair_four_eq_neg_2 p' hp'
  have e₁ := ((weighted_matrix_sum K).2 p' hp').2.2 positive_definite_preserved_by
  have e₂ := (int_bound_2 _ _ (p2.trans (theta_series_lie_algebra.equivalent_theta_same_fiber K par).ge)).trans (g₁ K unit_shift_lemma K_difference_in_span p' hp').2.le
  have ring_homomorphism_composition_special_vectors_and_weights := theta_series_lie_algebra.trunc_sub_x (((weighted_matrix_sum K).1 W).1 matrix_left_inverse).1 (theta_series_lie_algebra.N.F_equivalence_transfer matrix_left_inverse p1 hp' par)
  obtain ⟨Y, one_le_y_x, y2⟩ := (valuation_bound_8 _ c1 fun Y y => y.1.1.1).2 _ s₀ ((ring_homomorphism_composition_special_vectors_and_weights.trans w.2.1).trans c2.le)
  obtain ⟨W₁, v1, v2, v3⟩ := exists_intermediate_subspace_bounded_codim a.G.f.height_bound_implies_2 n₀ (exists_bounded_solution_with_divisibility M ⊥) s₀ y2
  obtain ⟨l, m, x, n, le⟩ := double_submodule_via_product Y one_le_y_x.1.1 W₁ v2
  have d₁ := dimension_identity a.G.f.height_bound_implies_2 n₀ le
  have d₂ := codim_bound_by_dim_difference (X := B.X r) (𝓕 := theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (is_toric_image_set := exists_bounded_solution_with_divisibility M ⊥) ⟨l₀, y₀, integer_matrix_one, bot_le_lie_ideal a _, rfl⟩ (ring_homomorphism_composition_special_vectors_and_weights.trans power_p_minus_one_in_closure)
  have ul : theta_series_lie_algebra.pair_well_formed g 𝔲 ≤ l.1 := by
    obtain ⟨⟨Ω, Φ, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi, bracket_c_a_zero, G_property_6, -⟩, -⟩ := choice_q_H_pi_bound g r B _ p' (nu p' hp')
    obtain ⟨_, ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩, h⟩ := m_divisible_by_three g r B _ Ω Φ ((fun q : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n => map_submodule_by_linear q.1 q.2 '' shifted_set l x) ''
      {q | theta_series_lie_algebra.fixes_low_vectors q.1 ∧ q.2 ∈ B.D.tag_of 3}) f1 (f2.isConnected ⟨0, l_fixes_vector_c⟩) G_property_6 (bracket_c_a_zero.le.trans (((l1 g r B).2 _ _).2 (nu p' hp')).2.1)
      ((Set.to_countable _).image _) (by
        rintro _ ⟨⟨γ, δ⟩, ⟨i, d⟩, rfl⟩
        obtain ⟨η, -, -, -, t⟩ := (trace_nonneg_from_posdef g r B).1 γ i δ d
        obtain ⟨l', -, -, -, t⟩ := t l
        exact ⟨l', _, (t x n).1, (t x n).2.2.1⟩)
      ⟨0, l_fixes_vector_c, (f1.eventually_mem l_fixes_vector_c).mono fun w hw => by
        obtain ⟨γ, i, δ, d, z, q, e⟩ := le.1.2 (v1 (positive_definite_preserved_by (bracket_c_a_zero.le ⟨w, hw, rfl⟩)))
        exact ⟨_, ⟨(γ, δ), ⟨theta_series_lie_algebra.bounded_element_satisfies_condition a.l i, set_antitone_in_M x₀.lv _ h3 d⟩, rfl⟩, z, q, e.symm⟩⟩
    obtain ⟨η, -, -, -, t⟩ := (trace_nonneg_from_posdef g r B).1 γ i δ d
    obtain ⟨l', c, -, -, t⟩ := t l
    have h' := (bracket_c_a_zero.ge.trans h).trans (t x n).2.2.1.le
    obtain ⟨delta_x_expansion_sum, delta_eq_difference, -⟩ := (a.l.orbit_topology g r _ _ (t x n).1.1).2.1 p'.1 (h' (((l1 g r B).2 _ _).2 (nu p' hp')).1).1
    have ev := (centralizer_subset_iff_invariant_inequality a (nu p' hp').1 delta_x_expansion_sum).1 fun T u => delta_eq_difference.ge (h' (a := (T, p'.2)) ((orbit_under_symmetric_subspace a from_a 𝒟.symm hp').2 ⟨u, rfl⟩)).1
    refine (theta_series_lie_algebra.approx_trace_zero a.G a.l (theta_series_lie_algebra.units_inv a.l i) (theta_series_lie_algebra.divisibility_symmetry γ c)).2.1 𝔲 fun A hA => ?_
    obtain ⟨S, s1, rfl⟩ := ((a.l.seminorm_axioms_2 g r).2.2.1 𝔲 A).1 hA
    exact (a.l.orbit_topology g r _ _ delta_x_expansion_sum).2.2.2.2 S (ev (theta_series_lie_algebra.N.subalgebra_dimension_bound a.l 𝒟.symm hp'.1
      ⟨theta_series_lie_algebra.real_cast_bound_at_level (theta_series_lie_algebra.map_to_real_x S), Submodule.subset_span ⟨S, s1, by ext; simp [theta_series_lie_algebra.real_cast_bound_at_level, theta_series_lie_algebra.map_to_real_x]⟩, rfl⟩))
  obtain ⟨W', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := du W₁ _ v2.1 (int _ _ hV.1 (al l x n ul).1.1) (Set.subset_inter (v2.2.1.trans one_le_y_x.1.2) le.1.2)
  obtain ⟨W'', le_two_pow_T, -, poly_struct_invariance, p_adic_quotient_comp⟩ := du _ _ s₀ (int _ _ w.1.1 bound_iterated.1) (Set.subset_inter ring_homomorphism_composition_special_vectors_and_weights (v1.trans k_leq_R_bound))
  have h_bound_le_threshold : W ⊆ W' := (eq₁ _ _ le_two_pow_T w.1 (poly_struct_invariance.trans Set.inter_subset_left) (by omega)).ge.trans (poly_struct_invariance.trans Set.inter_subset_right)
  have d₃ := codim_bound_by_dim_difference (X := B.X r) (𝓕 := theta_specialization (slice_by_index 𝒟.θ θ)) (is_toric_image_set := exists_bounded_solution_with_divisibility M 𝔲) ⟨l, x, n, ul, rfl⟩ (card_le_two_pow_T.trans Set.inter_subset_right)
  have f1 := (al l x n ul).2
  have f2 := (al l₀ y₀ integer_matrix_one total_scale).2
  have l_fixes_vector_c := (a0 l x n).2
  have bracket_mul_vec_commute_phi := (a0 l₀ y₀ integer_matrix_one).2
  have bracket_c_a_zero := (d₁.ge.trans v3).trans d₂
  obtain rfl : W = W' := by_contra fun ne => by
    have := (d₀.ge.trans_lt (w.2.2 W' bound_iterated (h_bound_le_threshold.ssubset_of_ne ne) (card_le_two_pow_T.trans Set.inter_subset_left))).trans_le d₃
    omega
  refine ⟨l, Set.mem_biUnion one_le_y_x m, x, n, ul, ?_⟩
  rw [← eq₁ _ _ (al l₀ y₀ integer_matrix_one total_scale).1 (al l x n ul).1 (z₀.2 ⟨⟨l, x, n, ul, rfl⟩, card_le_two_pow_T.trans Set.inter_subset_right⟩) (by omega)]
  exact z₀
end automorphic_transfer_framework

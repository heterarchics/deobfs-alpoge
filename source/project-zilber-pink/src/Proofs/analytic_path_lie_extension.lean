import Proofs.analytic_lie_extension

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem existence_of_minimal_neighborhood (G : composite_prop_bundle) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : F.presentation_data_descent_data_frobenius_lifting X θ 𝒯)
    {T : ℂ → A} (abs_le_one_cases : smooth_decay_condition fun t => θ (T t)) {i₀ : κ} (h1 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X ∧ θ (T t) i₀ ≠ 0) : ∃ W,
      F.is_irreducible_component_irreducible_component_dimension_3 X (F.theta_specialization θ) W ∧ T 0 ∈ W ∧ (∀ V, F.ring_like_structure_on_relation X (F.theta_specialization θ) V → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V) → W ⊆ V) ∧
        is_algebraically_dependent (F.dim X (F.theta_specialization θ) W) fun t => F.proportional_entries_from θ i₀ (T t) := by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := G.f.clifford_identities _ _ _ θ 𝒯 m
  have hW := matrix_right_inverse (T '' ball 0 1) (Set.image_subset_iff.2 fun t h => (h1 t h).1) ⟨_, 0, z0, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, P', -, -, rfl⟩ h
    simp only [Set.forall_mem_image] at h ⊢
    exact (mvPoly_eval_analytic abs_le_one_cases P).eq_zero_or_eq_zero_of_mul_eq_zero (mvPoly_eval_analytic abs_le_one_cases P') h (convex_ball _ _).isPreconnected)
  have w_of_EE_identity : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ {τ ∈ X | ∀ f ∈ F.theta_specialization θ, (∀ y ∈ T '' ball 0 1, f y = 0) → f τ = 0} :=
    fun t h => ⟨(h1 t h).1, fun f _ h' => h' _ ⟨t, h, rfl⟩⟩
  refine ⟨_, hW, w_of_EE_identity 0 z0, ?_, fun j => ?_⟩
  · rintro _ ⟨𝓕, h1, rfl⟩ h τ hτ
    exact ⟨hτ.1, fun f hf => hτ.2 f (h1 hf) (Set.forall_mem_image.2 fun t ht => (h t ht).2 f hf)⟩
  by_contra h
  refine Nat.not_succ_le_self _ ((((G.f.smoothness_lifted_2 _ _ ((matrix_left_inverse i₀).1 _ hW ⟨_, w_of_EE_identity 0 z0, (h1 0 z0).2⟩).1).1 _).2 ⟨j, fun R hR =>
    by_contra fun h0 => h ⟨R, h0, fun t ht => ?_⟩⟩).trans_eq ((G.f.dimension_equals_height _ _ _ θ 𝒯 m).2 _ i₀ hW ⟨_, w_of_EE_identity 0 z0, (h1 0 z0).2⟩).symm)
  have := hR _ ⟨_, ⟨w_of_EE_identity t ht, (h1 t ht).2⟩, rfl⟩
  rwa [aeval_rename] at this
theorem subalgebra_dimension_inequality (l : symplectic_orbit_axioms_bundle) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {𝔩 : Lie (g + r)} {p : triplet_structure (g + r)} (a1 : compatible_tau_lie 𝔩 p) :
    ∃ 𝔥, good_sequence_properties 𝔥 p ∧ pair_well_formed g 𝔲 ≤ 𝔥 ∧ 𝔩 ≤ 𝔥 ∧ product_height 𝔥 p + product_height (𝔩 ⊓ combined_lie_algebra 𝔲 p) p ≤ product_height 𝔩 p + product_height (combined_lie_algebra 𝔲 p) p := by
  obtain ⟨m1, double_poly_map, -⟩ := ((l.orbit_stabilizer_axioms_2 g r).2.2 _ a1.1).2.2.2.2.2 𝔲 hu
  have ad_J_is_idempotent_cubed := ((l.orbit_topology g r _ _ a1).2.2.2.1 _ (m1.top_divides_y0 l)).1
  have galois_division_valuation := fun 𝔨 (h : compatible_tau_lie 𝔨 p) => ((l.orbit_topology g r _ _ double_poly_map).2.2.2.1 _ h).2.2.2.2 (lie_subalgebra_in_normalizer l 𝔲 h.2.1)
  obtain ⟨transfer_integral_closure, galois_analytic_div⟩ := galois_division_valuation _ a1
  obtain ⟨stabilizer_axioms, chart_existence_3⟩ := ((l.orbit_topology g r _ _ transfer_integral_closure).2.2.2.1 _ (m1.top_divides_y0 l)).2.2.2.2 (sup_le
    ((((l.orbit_stabilizer_axioms_2 g r).2.2 _ a1.1).2.2.2.1 _ transfer_integral_closure.2.1).1 transfer_integral_closure) (le_sup_left.trans (LieSubalgebra.le_normalizer _)))
  have n1 := (galois_division_valuation _ ad_J_is_idempotent_cubed).2
  have shift_two := lie_ideal_monotone (inf_le_inf_left (pair_well_formed g 𝔲) (inf_le_left (a := 𝔩) (b := combined_lie_algebra 𝔲 p))) p
  have degree_triple := lie_ideal_monotone (show pair_well_formed g 𝔲 ⊔ 𝔩 ⊓ combined_lie_algebra 𝔲 p ≤ (pair_well_formed g 𝔲 ⊔ 𝔩) ⊓ combined_lie_algebra 𝔲 p from
    le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right)) p
  exact ⟨_, m1.up le_sup_right stabilizer_axioms.2.1, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, by omega⟩
theorem modification_preserving_properties (l : symplectic_orbit_axioms_bundle) {T₁ : ℂ → triplet_structure (g + r)} (h : analytic_matrix_path_property T₁) {P : triplet_structure (g + r) → Prop} (hP : ∀ᶠ t in 𝓝 0, P (T₁ t))
    (hn : ∃ t ∈ ball (0 : ℂ) 1, T₁ t ≠ T₁ 0) : ∃ T : ℂ → triplet_structure (g + r), analytic_matrix_path_property T ∧ T₁ 0 = T 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (T t)) ∧
      (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧ (∀ a, is_algebraically_dependent a (matrix_eq_entrywise T₁) → is_algebraically_dependent a (matrix_eq_entrywise T)) ∧ ∀ 𝔩 p, compatible_tau_lie 𝔩 p →
        (∀ t ∈ ball (0 : ℂ) 1, T t ∈ shifted_set 𝔩 p) → ∀ t ∈ ball (0 : ℂ) 1, T₁ t ∈ shifted_set 𝔩 p := by
  obtain ⟨ρ, r1, r2⟩ := special_vector_sum_or_zero hP
  refine ⟨fun t => T₁ (ρ * t), ⟨analytic_preserved_under_scaling h.1 fun t h => (r1 t h).2, fun t a => h.2 _ (r1 t a).2⟩, by simp, fun t a => (r1 t a).1,
    ?_, fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun 𝔩 p a b =>
      lie_orbit_local_to_global l h a (r2 (T₁ · ∈ shifted_set 𝔩 p) b)⟩
  by_contra! a
  obtain ⟨t, t1, t2⟩ := hn
  exact t2 ((analytic_on_ball_from h).eqOn_of_preconnected_of_eventuallyEq (g := fun _ i j => T₁ 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (r2 (T₁ · = T₁ 0) (by simpa using a)) t1)
theorem unit_eigenvalue_nonzero {κ : Type} {f : ℂ → κ → ℂ} (h : smooth_decay_condition f) {i : κ} (h0 : f 0 i ≠ 0) : ∀ᶠ t in 𝓝 0, f t i ≠ 0 :=
  (analytic_on_nhd_composition h i 0 (mem_ball_self one_pos)).continuousAt.eventually_ne h0
end N
open N

theorem opaque_combinatorial_result (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (a : lie_ideal_chart_cover_axioms_bundle) : analytic_continuation_statement := fun g =>
    chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (b.base_data_prop g) (b.spectral_dim_formula g)) (a.nonvanishing_bound g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO one_point_weighted_sum_probabilistic_independence_bounds hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.ps_val_galois g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.spectrum_ncard hO.1)
  have c1 := co_preserves_analyticity b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := modification_preserving_properties l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ monomial_two_var D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, monomial_two_var Z.β (co M p) i ≠ 0 ∧ monomial_two_var Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((unit_eigenvalue_nonzero c1 hc).and (unit_eigenvalue_nonzero (monomial_preserves_analyticity c1 D.α) hi)).and
      ((eventually_all.2 fun i => (unit_eigenvalue_nonzero (monomial_preserves_analyticity c1 Z.β) (hO.2 i).1).and (unit_eigenvalue_nonzero (monomial_preserves_analyticity c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) one_point_weighted_sum_probabilistic_independence_bounds))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := co_preserves_analyticity b hT M
  have abs_le_one_cases : smooth_decay_condition fun t => D.θ (T t) := monomial_preserves_analyticity c2 D.α
  obtain ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩ := existence_of_minimal_neighborhood G (θ := D.θ) D.model abs_le_one_cases fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have main_result_step_three : smooth_decay_condition fun t => F.proportional_entries_from D.θ i₀ (T t) := fun i => (abs_le_one_cases i).fun_div (abs_le_one_cases i₀) fun t h => (h1 t h).1.2
  have linear_bound_coefficient : smooth_decay_condition fun t => F.proportional_entries_from (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have h_val_eq_max := (G.f.trans_degree_bound _ _ _ _ _ main_result_step_three linear_bound_coefficient W_Ex_zero_if_EE_eigen).2 fun j => algebraic_dependence_polynomial_lie_extension_analytic k main_result_step_three (f := fun t => F.proportional_entries_from (co M) (none, c₀) (T t) j)
    (fun _ => linear_bound_coefficient j) fun t ht => is_algebraic_of_adjoin_range_div (x := D.θ (T t)) (h1 t ht).1.2
      (((b.local_analytic_stratification g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have ackermann_bound_by_A := a3 (0 + product_height 𝔩 (T 0)) _ (rank_bound_from_vanishing G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => perturbation_in_lie_normalizer l h a1 a2) h_val_eq_max
  have a_le_t_minus_invR_times_J_with_Q := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) h_val_eq_max
  obtain ⟨𝔥, n1, shift_two, degree_triple, square_cubic_bound⟩ := subalgebra_dimension_inequality l D.symm a1
  have triple_product_cubic_bound := (ha r 𝔲 D).2 _ _ n1 shift_two
  have product_bound_cubic_analytic_iteration_bounds := cell_lifting_data.degree_plus_finrank_identity_for_torus l (ha r 𝔲 D) a1.1
  have main_hypotheses_chain_one_2 : D.is_toric_image_set _ := ⟨_, _, n1, shift_two, rfl⟩
  refine ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.degree_monotone_in_subset G (((ha r 𝔲 D).1.least τ
    (subset_X w_of_EE_identity.1 hτ)).2 ⟨main_hypotheses_chain_one_2, W_cubed_zero _ ((ha r 𝔲 D).1.sub _ main_hypotheses_chain_one_2).1.1 (fun t h => element_in_closure _ (lie_ideal_kernel_subset degree_triple _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [cell_lifting_data.good_dim, cell_lifting_data.theta_specialization] at triple_product_cubic_bound product_bound_cubic_analytic_iteration_bounds ⊢
  omega
end theta_series_lie_algebra

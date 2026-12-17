import Proofs.stabilizer_submodule
import Proofs.uniform_bound_counting
import Proofs.automorphic_approximation_transfer
import Proofs.analytic_path_lie_extension

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.J
open almost_complex_lattice_automorphic automorphic_transfer_framework.L augmented_filter_structure matrix_quadratic_form_bounds.F Module Matrix Metric Filter Topology MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds smooth_decay_condition is_algebraically_dependent triplet_structure)
open theta_series_lie_algebra (chain_threshold_structure.mono chain_threshold_structure.tower_le_prod pair_well_formed)
open theta_series_lie_algebra.N (analytic_on_nhd_composition analytic_unit_composition unit_ball_iff special_vector_sum_or_zero analytic_preserved_under_scaling unit_eigenvalue_nonzero monomial_preserves_analyticity subset_X)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {x : ℂ → B.P r} {l k : B.L r} {p z : B.P r}

theorem injectivity_of_on_ball (x₀ : full_theorem_hypotheses) (h : p ∈ B.X r) (h' : z ∈ B.X r) (e : to_lex_ordering p = to_lex_ordering z) : p = z := by
  have c := ((x₀.ch B.D).1 _ N.analytic_path_existence.y0_in_domain_X).2
  have u := (x₀.aut B.D).2.2 _ N.analytic_path_existence.y0_in_domain_X
  have e' : B.D.co B.D.y₀ p.2 = B.D.co B.D.y₀ z.2 := funext fun i => congrFun e (.inr i)
  exact Prod.ext (Matrix.ext fun i j => congrFun e (.inl (i, j)))
    ((u.2.2.2 _ _ ((x₀.aut B.D).1 _ (u.2.1 _ (c _ h'.2).1)) (c _ h'.2).2.1).1 _ (e' ▸ (c _ h.2).2.1))
theorem composition_preserves_integrality_and_diophantine_approximation (h : is_good_embedding_p_adic_galois_framework x) : smooth_decay_condition fun t => to_lex_ordering (x t) := Sum.rec h.1.1 h.2.1
theorem implies_range_in_ball (h : is_good_embedding_p_adic_galois_framework x) : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ B.X r := fun t m => ⟨h.1.2 t m, h.2.2.1 t m⟩
theorem theta_composition_preserves (h : is_good_embedding_p_adic_galois_framework x) {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) : smooth_decay_condition fun t => θ (x t).2 := fun i =>
  let ⟨_, u, v⟩ := (b.jet_implies i).1
  (u.comp (differentiableOn_pi.2 h.2.1) fun t m => ⟨_, h.2.2.1 t m, rfl⟩).congr fun t m => v _ (h.2.2.1 t m)
theorem modification_preserving_properties (x₀ : full_theorem_hypotheses) (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) (h : is_good_embedding_p_adic_galois_framework x) {P : B.P r → Prop} (hP : ∀ᶠ t in 𝓝 0, P (x t)) : ∃ x' : ℂ → B.P r, is_good_embedding_p_adic_galois_framework x' ∧
    x 0 = x' 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (x' t)) ∧ (∀ n, is_algebraically_dependent n (fun t => to_lex_ordering (x t)) → is_algebraically_dependent n fun t => to_lex_ordering (x' t)) ∧
      ∀ l p, compatible_tau_lie l p → (∀ t ∈ ball (0 : ℂ) 1, x' t ∈ shifted_set l p) → ∀ t ∈ ball (0 : ℂ) 1, x t ∈ shifted_set l p := by
  obtain ⟨ρ, r1, r2⟩ := special_vector_sum_or_zero hP
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  refine ⟨fun t => x (ρ * t), ⟨⟨analytic_preserved_under_scaling h.1.1 fun t h => (r1 t h).2, fun t a => h.1.2 _ (r1 t a).2⟩, analytic_preserved_under_scaling h.2.1 fun t h => (r1 t h).2,
    fun t a => h.2.2.1 _ (r1 t a).2, ?_⟩, by simp, fun t a => (r1 t a).1,
    fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun l p a b t m => ?_⟩
  · by_contra! a
    obtain ⟨t, t1, t2⟩ := h.2.2.2
    exact t2 (injectivity_of_on_ball x₀ (implies_range_in_ball h t t1) (implies_range_in_ball h 0 z0) (funext fun i => (analytic_on_nhd_composition (composition_preserves_integrality_and_diophantine_approximation h) i).eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => to_lex_ordering (x 0) i) analyticOnNhd_const (convex_ball _ _).isPreconnected z0
      ((r2 (x · = x 0) (by simpa using a)).mono fun s e => by simp only [e]) t1))
  · obtain ⟨_, rfl, e⟩ := m_divisible_by_three g r B Unit (ball 0 1) (fun w => x (w ())) {shifted_set l p} isOpen_ball
      ((convex_ball _ _).isConnected (nonempty_ball.2 one_pos)) (analyticOnNhd_pi_iff.2 fun i => analytic_unit_composition (analytic_on_nhd_composition (composition_preserves_integrality_and_diophantine_approximation h) i))
      (Set.image_subset_iff.2 fun _ hw => implies_range_in_ball h _ (unit_ball_iff.1 hw)) (Set.countable_singleton _) (fun _ e => ⟨l, p, a, e⟩)
      ⟨0, mem_ball_self one_pos, ((continuous_apply ()).tendsto (0 : Unit → ℂ)).eventually
        (p := (x · ∈ ⋃₀ {shifted_set l p})) (by simpa using r2 (x · ∈ shifted_set l p) b)⟩
    exact e ⟨fun _ => t, unit_ball_iff.2 m, rfl⟩
theorem order_bound_from_local_containment (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (h : is_good_embedding_p_adic_galois_framework x) (n : compatible_tau_lie l (x 0)) (s : ∀ t ∈ ball (0 : ℂ) 1, x t ∈ shifted_set l (x 0)) :
    is_algebraically_dependent (0 + product_height l (x 0)) fun t => to_lex_ordering (x t) := by
  obtain ⟨-, e, -, 𝒬, q_bracket_bound, pm_identity⟩ := choice_q_H_pi_bound g r B l _ n
  rw [← e]
  exact N.rank_bound_via_tangent (S := {u | ∃ z ∈ shifted_set l (x 0), u = Sum.elim Empty.elim (to_lex_ordering z)}) a.G.f.trans_degree_submodule (w := fun _ => Empty.elim) (·.elim)
    (composition_preserves_integrality_and_diophantine_approximation h) (fun j => (j 0).elim) (fun t m => ⟨_, s t m, rfl⟩) fun Δ u => pm_identity Δ fun P m => u _ (N.eval_polynomial_in_ring N.coordinate_projection_in_subalgebra P) (by
      rintro _ ⟨z, w, rfl⟩; exact q_bracket_bound P m z w)
theorem subset_implies_order_leq (l1 : dimension_and_lattice_properties) (h : compatible_tau_lie l p) (h' : compatible_tau_lie k p) (s : shifted_set l p ⊆ shifted_set k p) : product_height l p ≤ product_height k p :=
  ((((((l1 g r B).2 l p).2 h).2.2.2 k h').2.2.2.1 s).trans_eq (by rw [inf_comm])).trans ((((l1 g r B).2 k p).2 h').2.2.2 l h).2.2.1
theorem order_leq_implies_subset (h : l ≤ k) : shifted_set l p ⊆ shifted_set k p := fun _ u => ⟨theta_series_lie_algebra.lie_ideal_kernel_subset h.1 _ u.1, lie_ideal_kernel_subset h.2 u.2⟩
theorem submodule_finrank_identity (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) (h : compatible_tau_lie l p) : compatible_tau_lie (pair_well_formed g 𝔲 ⊔ l.1, l.2) p ∧
    product_height (pair_well_formed g 𝔲 ⊔ l.1, l.2) p + theta_series_lie_algebra.product_height (pair_well_formed g 𝔲 ⊓ l.1) p.1 = product_height l p + theta_series_lie_algebra.product_height (pair_well_formed g 𝔲) p.1 := by
  have nu := (((a.l.orbit_stabilizer_axioms_2 g r).2.2 _ h.1.1).2.2.2.2.2 𝔲 witt_trunc_lift).2.1
  obtain ⟨m1, double_poly_map⟩ := ((a.l.orbit_topology g r _ _ nu).2.2.2.1 _ h.1).2.2.2.2 (theta_series_lie_algebra.N.lie_subalgebra_in_normalizer a.l 𝔲 h.1.2.1)
  have e : filter_add_step (pair_well_formed g 𝔲 ⊔ l.1) = filter_add_step l.1 := le_antisymm ((project_lie_subalgebra_monotone ((sup_le_sup_right (bounded_and_property a nu.2.1).1 _).trans
    (sup_lie_eq_project a h.1.2.1).le)).trans (map_le_self_coproduct_maps_and_lie_subalgebra_structure a)) (project_lie_subalgebra_monotone le_sup_right)
  have ad_J_is_idempotent_cubed := (domination_decomposition a m1).2.1
  have galois_division_valuation := (domination_decomposition a h.1).2.1
  refine ⟨⟨m1, h.2⟩, ?_⟩
  rw [rank_formula_two_times_dim a h.1.2.1, rank_formula_two_times_dim (l := (pair_well_formed g 𝔲 ⊔ l.1, l.2)) a m1.2.1, show p_lifts_to_ring (B := B) (pair_well_formed g 𝔲 ⊔ l.1, l.2) = p_lifts_to_ring l by
    simp only [p_lifts_to_ring, p_is_unit, e]]
  rw [e] at ad_J_is_idempotent_cubed
  dsimp only
  omega
theorem tensor_product_independence {κ κ' κ₂ : Type} {u : κ → ℂ} {v : κ' → ℂ} {w : κ₂ → ℂ} {i₀ j₀} (hu : u i₀ ≠ 0) (boolean_component_weight : v j₀ ≠ 0) (h : theta_series_lie_algebra.algebraic_dependence_over_subfield_theta_series_lie_algebra ⊥ u w) :
    theta_series_lie_algebra.algebraic_dependence_over_subfield_theta_series_lie_algebra ⊥ (fun i : κ × κ' => u i.1 * v i.2) fun i : κ₂ × κ' => w i.1 * v i.2 := fun c₀ c => by
  have m : ∀ i j : κ × κ', u i.1 * v i.2 / (u j.1 * v j.2) ∈ theta_series_lie_algebra.pair_action_identity ⊥ fun i : κ × κ' => u i.1 * v i.2 := fun i j =>
    (le_sup_right (a := (⊥ : Subfield ℂ))) (Subfield.subset_closure ⟨j, i, rfl⟩)
  have le : theta_series_lie_algebra.pair_action_identity ⊥ u ≤ theta_series_lie_algebra.pair_action_identity ⊥ fun i : κ × κ' => u i.1 * v i.2 := sup_le bot_le (Subfield.closure_le.2 fun _ ⟨i, j, e⟩ => by
    rw [e, ← mul_div_mul_right _ _ boolean_component_weight]; exact m (j, j₀) (i, j₀))
  rw [mul_div_mul_comm, ← mul_div_mul_left (v c.2) _ hu]
  exact ((h c₀.1 c.1).ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ) (RingHom.injective _) rfl).mul
    (isAlgebraic_algebraMap (⟨_, m (i₀, c.2) (i₀, c₀.2)⟩ : theta_series_lie_algebra.pair_action_identity ⊥ _))

set_option maxHeartbeats 800000 in
theorem analytic_path_special_point_under_full_hypotheses (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (m_divisible_by_three : analytic_continuation_property_automorphic_transfer_framework_2) (monomial_to_poly : property_existence_and_separation) (as : property_growth_bound) (al : property_dimension_bound) : analytic_extension_criterion := fun g =>
    chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (al g)) (chain_threshold_structure.tower_le_prod (as g) (monomial_to_poly g)))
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

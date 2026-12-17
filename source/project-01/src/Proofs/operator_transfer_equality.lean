import Proofs.manifold_chart_structure
import Proofs.unitary_trace_norm
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace operator_trace_invariance
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : clifford_module_structure n V} {Z₀ Z : compact_riemannian_manifold_data n} {K₀ : cone_data_transcendence_cone_existence G Z₀} {K : cone_data_transcendence_cone_existence G Z}
  {Φ : Z₀.M ≃ₜ Z.M}

theorem stab_inter (d2 : rep_bundle_conditions) (d3 : endomorphism_bundle_conditions) {e : K.S →L[ℂ] K₀.S} {e' : K₀.S →L[ℂ] K.S} (he : representation_compatibility K₀ K Φ e) (r : ∀ u, e (e' u) = u)
    {X : K.S →L[ℂ] K.S} {X₀ : K₀.S →L[ℂ] K₀.S} {a : Z.M → V →L[ℂ] V} {a₀ : Z₀.M → V →L[ℂ] V} (hX : K.commutes_with_family X a) (h_x_nonneg : K₀.commutes_with_family X₀ a₀)
    (h : ∀ x, ∃ c : refined_local_solution_data n Z.M, smooth_chart_with_positive_determinant c ∧ smooth_chart_with_positive_determinant (lift_2 Φ c) ∧ Φ x ∈ c.source ∧ G.bundle_endomorphism_rep a c (c (Φ x)) = G.bundle_endomorphism_rep a₀ (lift_2 Φ c) (c (Φ x))) :
    conjugate_operator e e' X = X₀ := by
  have key : ∀ s, e (X s) = X₀ (e s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c, sc, pointwise_subset_of_family_eq, m, q⟩ := h x
    have m₀ : x ∈ (lift_2 Φ c).source := ⟨trivial, m⟩
    have t : c (Φ x) ∈ c.target := c.map_source m
    have t₀ : c (Φ x) ∈ (lift_2 Φ c).target := (lift_2 Φ c).map_source m₀
    have e1 : G.rep (K.ι (X s)) c (c (Φ x)) = G.bundle_endomorphism_rep a c (c (Φ x)) (G.rep (K.ι s) c (c (Φ x))) := by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (hX s)]
      exact (((d3 n V G Z).2.1 c sc _ t).1 a).2.1 (K.ι s)
    have e2 : G.rep (K₀.ι (X₀ (e s))) (lift_2 Φ c) (c (Φ x)) = G.bundle_endomorphism_rep a₀ (lift_2 Φ c) (c (Φ x)) (G.rep (K₀.ι (e s)) (lift_2 Φ c) (c (Φ x))) := by
      rw [show K₀.ι (X₀ (e s)) = fun x => a₀ x (K₀.ι (e s) x) from funext (h_x_nonneg (e s))]
      exact (((d3 n V G Z₀).2.1 _ pointwise_subset_of_family_eq _ t₀).1 a₀).2.1 (K₀.ι (e s))
    have phi_preserves_sum_condition : G.rep (K₀.ι (e (X s))) (lift_2 Φ c) (c (Φ x)) = G.rep (K₀.ι (X₀ (e s))) (lift_2 Φ c) (c (Φ x)) := by
      rw [he c sc (X s) _ t, e1, e2, he c sc s _ t, q]
    have period_matrix_col0 := (((d2 n V G Z₀).1 (K₀.ι (e (X s))) x).2 _ pointwise_subset_of_family_eq m₀).1
    have period_matrix_col1 := (((d2 n V G Z₀).1 (K₀.ι (X₀ (e s))) x).2 _ pointwise_subset_of_family_eq m₀).1
    have third_moment_residual := congrArg (G.Γ (continuous_linear_map (lift_2 Φ c) (c (Φ x)))) phi_preserves_sum_condition
    exact period_matrix_col0.trans (third_moment_residual.trans period_matrix_col1.symm))
  exact ContinuousLinearMap.ext fun u => (key (e' u)).trans (congrArg X₀ (r u))

end operator_trace_invariance

theorem implies_homeomorphism_invariance : full_hypotheses → homeomorphism_invariance := by
  intro H n V _ _ _ G Z K Z₀ K₀ Φ modular_j_invariant_p_integrality_derivatives sc
  obtain ⟨rel_iff_char_equiv, c_prime_is_valid⟩ := (H.poly_q n Z₀ Z Φ).2 modular_j_invariant_p_integrality_derivatives
  obtain ⟨df', -⟩ := (H.poly_q n Z₀ Z Φ).1 rel_iff_char_equiv
  obtain ⟨e, he, -⟩ := H.lie_adjoint_and_bilinear_forms n V G Z K Z₀ K₀ Φ rel_iff_char_equiv
  obtain ⟨e', coroot_commutes_with_other_e, -⟩ := H.lie_adjoint_and_bilinear_forms n V G Z₀ K₀ Z K Φ.symm df'
  have iso := (H.matrix_bound_from_data n V G Z K Z₀ K₀ Φ rel_iff_char_equiv e e' he coroot_commutes_with_other_e).1
  have rational_theta_series := H.least_value_vanishing n V G Z K Z₀ K₀ Φ rel_iff_char_equiv e e' he coroot_commutes_with_other_e sc
  obtain ⟨p, b', f'⟩ := (H.ideal_witness_finite_set_property n V G Z).2 K
  obtain ⟨p₀, h_e0, f₀'⟩ := (H.ideal_witness_finite_set_property n V G Z₀).2 K₀
  have sum_is_type_fn : ∀ (Z : compact_riemannian_manifold_data n) (c : refined_local_solution_data n Z.M), complex_differentiable_chart c → smooth_chart_with_positive_determinant c := fun Z c h => ((H.D1 n Z).1 c h).1
  have linear_factor_bound_expression_positivity : ∀ (Z : compact_riemannian_manifold_data n) (K : cone_data_transcendence_cone_existence G Z), K.commutes_with_family K.P.N fun _ => G.N := fun Z K =>
    (H.operator_lift_algebra n V G Z K).1 (fun _ => G.N) ((H.ring_hom_valuation_descend n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
  have cN : conjugate_operator e e' K.P.N = K₀.P.N := operator_trace_invariance.stab_inter H.D2 H.ring_hom_valuation_descend he iso.right (linear_factor_bound_expression_positivity Z K) (linear_factor_bound_expression_positivity Z₀ K₀) fun x => by
    obtain ⟨c, hc, m⟩ : ∃ c : refined_local_solution_data n Z.M, complex_differentiable_chart c ∧ Φ x ∈ c.source := ⟨_, Z.c_prime_is_valid (Φ x), mem_chart_source _ _⟩
    have m₀ : x ∈ (lift_2 Φ c).source := ⟨trivial, m⟩
    have t₀ : c (Φ x) ∈ (lift_2 Φ c).target := (lift_2 Φ c).map_source m₀
    exact ⟨c, sum_is_type_fn Z c hc, sum_is_type_fn Z₀ _ (c_prime_is_valid c hc), m, ((H.ring_hom_valuation_descend n V G Z).2.2.1 c hc _ (c.map_source m)).2.2.1.trans
      ((H.ring_hom_valuation_descend n V G Z₀).2.2.1 _ (c_prime_is_valid c hc) _ t₀).2.2.1.symm⟩
  refine ⟨(H.p_adic_quotient_completion K.S K.P K₀.S K₀.P e e' _ _ b' h_e0 p p₀ iso f' f₀').1, fun r r₀ b b₀ f f₀ μ μ₀ h => ?_⟩
  obtain ⟨-, -, inv, -⟩ := H.p_adic_quotient_completion K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀
  obtain ⟨-, c2, -, four_element_fin_vector⟩ := H.gl_valuation_lift K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀ cN
  obtain rfl : r = r₀ := (H.p_adic_quotient_completion K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀).1
  have k : connection_exists_locally μ := fun z => by
    obtain ⟨c, W, a, -⟩ := h (Φ.symm z)
    rw [Φ.apply_symm_apply] at a
    exact ⟨c, W, a⟩
  have k₀ : connection_exists_locally μ₀ := fun x => by
    obtain ⟨c, W, -, a⟩ := h x
    exact ⟨_, W, a⟩
  obtain ⟨a1, -, a3, -⟩ := H.K1 n V G Z K μ k
  have pair_eliminate : conjugate_operator e e' (K.a_component μ) = K₀.a_component μ₀ := operator_trace_invariance.stab_inter H.D2 H.ring_hom_valuation_descend he iso.right a1 (H.K1 n V G Z₀ K₀ μ₀ k₀).1 fun x => by
    obtain ⟨c, W, ⟨h1, h2, h3⟩, g1, g2, eta2_over_eta3_cubed⟩ := h x
    refine ⟨c, sum_is_type_fn Z c h1, sum_is_type_fn Z₀ _ g1, h2, ?_⟩
    have u0 : P_monotone_decreasing (pullback_endomorphism μ₀ (lift_2 Φ c) (c (Φ x))) = P_monotone_decreasing (fderiv ℝ W (c (Φ x))) := eta2_over_eta3_cubed.self_of_nhds.2
    have u := h3.self_of_nhds.2.trans u0.symm
    have t₀ : c (Φ x) ∈ (lift_2 Φ c).target := (lift_2 Φ c).map_source g2
    rw [(((H.ring_hom_valuation_descend n V G Z).2.2.1 c h1 _ (c.map_source h2)).2.2.2.2.2.2.1 μ).1, (((H.ring_hom_valuation_descend n V G Z₀).2.2.1 _ g1 _ t₀).2.2.2.2.2.2.1 μ₀).1]
    unfold clifford_module_structure.a_component
    rw [u]
  have shifted_cl_index := c2 _ a3
  rw [four_element_fin_vector rational_theta_series] at inv shifted_cl_index
  have q := operator_trace_invariance.closure_relation_check (self_matrix_representation b (K.a_component μ)) inv
  rw [shifted_cl_index, pair_eliminate] at q
  have v1 := ((H.M0 _).2 (self_matrix_representation b (K.a_component μ)) (self_matrix_representation b (K.a_component μ))).1
  have v2 := ((H.M0 _).2 (self_matrix_representation b₀ (K₀.a_component μ₀)) (self_matrix_representation b₀ (K₀.a_component μ₀))).1
  exact operator_trace_invariance.norm_from_inner_product (v1.trans (q.symm.trans v2.symm))

end ideal_saturation_main_theorems.spectral_sl2_analytic

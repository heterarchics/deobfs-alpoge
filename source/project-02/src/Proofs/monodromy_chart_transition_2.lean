import Proofs.box_twist_implication_chain

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open _root_.bounded_height_framework.height_bound_conjectures_2.Order

private theorem dense_action_restriction_monodromy_covering_lifts {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω : Set X} (h : valid_polarization_structure G π univ) : valid_polarization_structure G π Ω where
  covering := fun x _ => h.covering x (mem_univ x)
  cont := h.cont
  inv := h.inv
  surj := fun x _ => h.surj x (mem_univ x)
  trans := fun z z' _ hz' => h.trans z z' (mem_univ _) hz'

private theorem implies_valuation_dimension_and_covering_bounds {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {φ : X → ℝ}
    (h : U.is_difference_of_basis_elements φ) : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem eval_delta_chart_transition {X : Type} {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (L : lifting_data_valuation_ring_axioms (n + 1) × lifting_data_valuation_ring_axioms (n + 1))
    (s : ℂ) : MvPolynomial.eval (scaled_y0 s) (U.line_chart L).Δ = MvPolynomial.eval (L.1 + s • L.2) U.Δ := by
  simp only [structure_with_polynomial_data.line_chart, MvPolynomial.aeval_eq_bind₁]
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  congr 1
  show _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _
  congr 1
  funext i
  simp [scaled_y0, mul_comm]

private theorem mem_domain_chart_transition {X : Type} {n : ℕ} {U : structure_with_polynomial_data X (n + 1)}
    {L : lifting_data_valuation_ring_axioms (n + 1) × lifting_data_valuation_ring_axioms (n + 1)} {s : ℂ} {x : X} (hx : x ∈ (U.line_chart L).fiber_of_p (scaled_y0 s)) :
    x ∈ U.fiber_of_p (L.1 + s • L.2) := by
  obtain ⟨⟨h_sub_eq, hxL⟩, hxs⟩ := hx
  have hs : U.p x (Fin.last n) = s := congrFun hxs 0
  refine ⟨h_sub_eq, ?_⟩
  show U.p x = L.1 + s • L.2
  rw [← hs]
  exact hxL

private theorem pullback_property_preserved_under_transition {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
    (frame : order_local_trivialization_property_order_weight_and_properties_3) {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (π : Z → X) (L : lifting_data_valuation_ring_axioms (n + 1) × lifting_data_valuation_ring_axioms (n + 1))
    (hU : U.valid_branch_chart) (hπ : valid_polarization_structure G π U.Ω) {f : Z → ℂ} (hf : (U.pull π).monodromy_around_circle f) :
    ((U.line_chart L).pull π).monodromy_around_circle f := by
  have hfr := frame (n + 1) X Z G U π hU hπ
  intro O' σ hσ ξ hξ
  obtain ⟨h_comap_bound, h_derivation_in, h_sigma_pow⟩ := hσ
  obtain ⟨⟨sym_implies, has_deriv_at_smul_single⟩, hp⟩ := h_sigma_pow ξ hξ
  obtain ⟨O, τ, hτ, hO, h_nonvanish_2⟩ := hfr.2.2.1 (σ ξ) sym_implies
  have hloc := (hfr.2.1 O τ hτ).2.2 _ hO
  rw [h_nonvanish_2] at hloc
  have xi_ne_zero : U.p (π (σ ξ)) (Fin.last n) = ξ 0 := congrFun hp 0
  have hA : L.1 + ξ 0 • L.2 = U.p (π (σ ξ)) := by rw [← xi_ne_zero]; exact has_deriv_at_smul_single.symm
  have normalized_cross_term : Differentiable ℂ fun ζ : lifting_data_valuation_ring_axioms 1 => L.1 + ζ 0 • L.2 := by fun_prop
  have ht : Tendsto σ (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (σ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h_derivation_in.continuousAt (h_comap_bound.mem_nhds hξ),
      Filter.mem_of_superset (h_comap_bound.mem_nhds hξ) fun ζ hζ => (h_sigma_pow ζ hζ).1.1⟩
  have heq : (f ∘ σ) =ᶠ[𝓝 ξ] (f ∘ τ) ∘ fun ζ : lifting_data_valuation_ring_axioms 1 => L.1 + ζ 0 • L.2 := by
    filter_upwards [ht.eventually hloc, h_comap_bound.mem_nhds hξ] with ζ h1 h2
    obtain ⟨⟨-, pair_component_2⟩, obtain_result_11⟩ := h_sigma_pow ζ h2
    have zeta_nonneg : U.p (π (σ ζ)) (Fin.last n) = ζ 0 := congrFun obtain_result_11 0
    have h_eq_u_p_apply : L.1 + ζ 0 • L.2 = U.p (π (σ ζ)) := by rw [← zeta_nonneg]; exact pair_component_2.symm
    simp only [Function.comp_apply, h_eq_u_p_apply]
    exact congrArg f h1.symm
  have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ fun ζ : lifting_data_valuation_ring_axioms 1 => L.1 + ζ 0 • L.2) ξ :=
    ((hf O τ hτ).differentiableAt (hτ.1.mem_nhds (hA ▸ hO))).comp ξ (normalized_cross_term ξ)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

private theorem analytic_continuation_bound_monodromy_covering_lifts {X : Type} [TopologicalSpace X] (A : dynamical_system_data X) (i : ℕ) (σ : ℂ → A.finite_intermediate_fields i) (m : ℝ)
    (h : A.subadditive_monotone_function_weight_system_pairing_2 (A.proj i ∘ σ) (A.has_linear_cocycle m)) :
    monodromy_group_property (A.N i) (Quotient.mk'' : A.Z → A.finite_intermediate_fields i) σ (row_op_closed_property A.c m) := by
  filter_upwards [h] with r hr γ hγ h_rewrite_4 g hg
  obtain ⟨l, hl, b, hb⟩ := hr γ hγ (fun θ hθ => by
    show A.proj i (Quotient.mk'' (γ θ)) = A.proj i (σ (circleMap 0 r θ))
    rw [h_rewrite_4 θ hθ]) (g : A.G) hg
  refine ⟨l, hl, b, fun t => ?_⟩
  show A.c t (((g ^ l : A.N i) : A.G) • b) = _
  rw [Subgroup.coe_pow]
  exact hb t

theorem main_result_120 : implication_prop_7 := by
  intro f_is_additive frame lifted_polynomial levels curve_decomposition_on_zero_set def_X core_K_indexed n X _ U A ψ hU hψ h_rotation_invariant i k V L c hV hmaps infimum_related_value hL hc delta_neighborhood
  have : Nonempty A.T := ⟨A.t₀⟩
  have h_pos_zero_two := levels X A i
  have hcont : Continuous (A.proj i) := h_pos_zero_two.2.2.1.continuous
  have hP : valid_polarization_structure (A.N i) (Quotient.mk'' : A.Z → A.finite_intermediate_fields i) univ := h_pos_zero_two.2.2.2.1
  have hπ : valid_polarization_structure (A.N i) (Quotient.mk'' : A.Z → A.finite_intermediate_fields i) V.Ω := dense_action_restriction_monodromy_covering_lifts hP
  have h_has_good_limit_6 : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (ψ ∘ A.proj i) :=
    ((curve_decomposition_on_zero_set n X U hU).2 (k + 1) (A.finite_intermediate_fields i) V (A.proj i) hV.1 hcont.continuousOn hmaps infimum_related_value).2.2.2 ψ hψ
  obtain ⟨f, hf, z₀, hz₀, hfz₀⟩ := core_K_indexed X A i (k + 1) V L c hV hL hc delta_neighborhood
  obtain ⟨O, hOo, h_identity_fixes_period, hO⟩ := lifted_polynomial (k + 1) (A.finite_intermediate_fields i) A.Z (A.N i) V Quotient.mk'' f hV hπ hf.1 ⟨z₀, hz₀, hfz₀⟩
  have has_deriv_at_smul_single := f_is_additive.line k
  refine ((has_deriv_at_smul_single.2.2.1 O hOo h_identity_fixes_period).and_eventually (has_deriv_at_smul_single.2.2.2.2.2 (A.finite_intermediate_fields i) V hV.1)).mono ?_
  rintro l ⟨⟨s, hs⟩, homogeneous_submodule_as_span, -, -, h_submodule_3, -, h_cong_lift, -, -⟩
  have hsum : growth_bound_condition_order_weight_and_properties (V.line_chart l) Quotient.mk'' f L := by
    refine ⟨pullback_property_preserved_under_transition frame V Quotient.mk'' l hV.1 hπ hf.1, ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨C, fun x hx => hC x hx.1⟩
  have h_interp_transfer : ∀ σ, (V.line_chart l).power_series_interpolation_condition σ → U.power_series_interpolation_condition (A.proj i ∘ σ) :=
    ((curve_decomposition_on_zero_set n X U hU).2 1 (A.finite_intermediate_fields i) (V.line_chart l) (A.proj i) homogeneous_submodule_as_span hcont.continuousOn
      (fun x hx => hmaps hx.1) fun j => h_submodule_3 _ (infimum_related_value j)).1
  refine def_X (A.finite_intermediate_fields i) A.Z (A.N i) A.T (V.line_chart l) Quotient.mk'' A.c f (ψ ∘ A.proj i) L homogeneous_submodule_as_span
    (dense_action_restriction_monodromy_covering_lifts hP) A.w_bounded_cocycle (fun g s t => A.int_matrix_to_rat_smul g s t) (h_cong_lift _ h_has_good_limit_6) (h_cong_lift L (implies_valuation_dimension_and_covering_bounds hL))
    hsum ⟨s, ?_, fun x hx => (hO _ hs).2 x (mem_domain_chart_transition hx)⟩
    fun σ a hσ ha => analytic_continuation_bound_monodromy_covering_lifts A i σ (-a) (h_rotation_invariant (A.proj i ∘ σ) a (h_interp_transfer σ hσ) ha)
  show MvPolynomial.eval (scaled_y0 s) (V.line_chart l).Δ ≠ 0
  rw [eval_delta_chart_transition]
  exact (hO _ hs).1

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition

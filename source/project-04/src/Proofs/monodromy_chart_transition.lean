import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

private theorem dense_action_restriction_monodromy_covering_lifts {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω : Set X} (h : covering_group_action G π univ) : covering_group_action G π Ω where
  covering := fun x _ => h.covering x (mem_univ x)
  cont := h.cont
  inv := h.inv
  surj := fun x _ => h.surj x (mem_univ x)
  trans := fun z z' _ hz' => h.trans z z' (mem_univ _) hz'

private theorem implies_valuation_dimension_and_covering_bounds {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {φ : X → ℝ}
    (h : U.is_difference_of_basis_elements φ) : U.HasGoodLimit φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem eval_delta_chart_transition {X : Type} {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (L : complex_vector_main_multivariable_approximation (n + 1) × complex_vector_main_multivariable_approximation (n + 1))
    (s : ℂ) : MvPolynomial.eval (frame_point_map s) (U.line_chart L).Δ = MvPolynomial.eval (L.1 + s • L.2) U.Δ := by
  simp only [structure_with_polynomial_data.line_chart, MvPolynomial.aeval_eq_bind₁]
  rw [MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  congr 1
  show _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _
  congr 1
  funext i
  simp [frame_point_map, mul_comm]

private theorem mem_domain_chart_transition {X : Type} {n : ℕ} {U : structure_with_polynomial_data X (n + 1)}
    {L : complex_vector_main_multivariable_approximation (n + 1) × complex_vector_main_multivariable_approximation (n + 1)} {s : ℂ} {x : X} (hx : x ∈ (U.line_chart L).fiber_of_p (frame_point_map s)) :
    x ∈ U.fiber_of_p (L.1 + s • L.2) := by
  obtain ⟨⟨h_sub_eq, hxL⟩, hxs⟩ := hx
  have hs : U.p x (Fin.last n) = s := congrFun hxs 0
  refine ⟨h_sub_eq, ?_⟩
  show U.p x = L.1 + s • L.2
  rw [← hs]
  exact hxL

private theorem pullback_property_preserved_under_transition {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
    (frame : order_local_trivialization_property_order_weight_and_properties_3) {n : ℕ} (U : structure_with_polynomial_data X (n + 1)) (π : Z → X) (L : complex_vector_main_multivariable_approximation (n + 1) × complex_vector_main_multivariable_approximation (n + 1))
    (hU : U.valid_branch_chart) (hπ : covering_group_action G π U.Ω) {f : Z → ℂ} (hf : (U.pull π).holomorphic_on_chart f) :
    ((U.line_chart L).pull π).holomorphic_on_chart f := by
  have hfr := frame (n + 1) X Z G U π hU hπ
  intro O' σ hσ ξ hξ
  obtain ⟨h_comap_bound, h_derivation_in, h_sigma_pow⟩ := hσ
  obtain ⟨⟨sym_implies, has_deriv_at_smul_single⟩, hp⟩ := h_sigma_pow ξ hξ
  obtain ⟨O, τ, hτ, hO, h_nonvanish⟩ := hfr.2.2.1 (σ ξ) sym_implies
  have hloc := (hfr.2.1 O τ hτ).2.2 _ hO
  rw [h_nonvanish] at hloc
  have xi_ne_zero : U.p (π (σ ξ)) (Fin.last n) = ξ 0 := congrFun hp 0
  have hA : L.1 + ξ 0 • L.2 = U.p (π (σ ξ)) := by rw [← xi_ne_zero]; exact has_deriv_at_smul_single.symm
  have normalized_cross_term : Differentiable ℂ fun ζ : complex_vector_main_multivariable_approximation 1 => L.1 + ζ 0 • L.2 := by fun_prop
  have ht : Tendsto σ (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (σ ξ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h_derivation_in.continuousAt (h_comap_bound.mem_nhds hξ),
      Filter.mem_of_superset (h_comap_bound.mem_nhds hξ) fun ζ hζ => (h_sigma_pow ζ hζ).1.1⟩
  have heq : (f ∘ σ) =ᶠ[𝓝 ξ] (f ∘ τ) ∘ fun ζ : complex_vector_main_multivariable_approximation 1 => L.1 + ζ 0 • L.2 := by
    filter_upwards [ht.eventually hloc, h_comap_bound.mem_nhds hξ] with ζ h1 h2
    obtain ⟨⟨-, pair_component_2⟩, obtain_result_10⟩ := h_sigma_pow ζ h2
    have zeta_nonneg : U.p (π (σ ζ)) (Fin.last n) = ζ 0 := congrFun obtain_result_10 0
    have h_eq_u_p_apply : L.1 + ζ 0 • L.2 = U.p (π (σ ζ)) := by rw [← zeta_nonneg]; exact pair_component_2.symm
    simp only [Function.comp_apply, h_eq_u_p_apply]
    exact congrArg f h1.symm
  have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ fun ζ : complex_vector_main_multivariable_approximation 1 => L.1 + ζ 0 • L.2) ξ :=
    ((hf O τ hτ).differentiableAt (hτ.1.mem_nhds (hA ▸ hO))).comp ξ (normalized_cross_term ξ)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

theorem opaque_order_main_result : order_chain_hypothesis := by
  intro f_is_additive pull frame core_K_indexed lifted_polynomial to_multilinear_map d A n X _ U y L c hU h_trans_basis_2 hL hc delta_neighborhood
  have hinj : ∀ x, Function.Injective (y x) := fun x => (h_trans_basis_2.2.1 x).1
  obtain ⟨Z, _, _, π, ι, hP⟩ := (pull (d + 2) X y h_trans_basis_2.1 hinj).2 A
  have hπ : covering_group_action A.G π U.Ω := dense_action_restriction_monodromy_covering_lifts hP.1
  obtain ⟨f, hf, z₀, hz₀, hfz₀⟩ := core_K_indexed (n + 1) (d + 2) A X Z U y π ι L c hU h_trans_basis_2.1 hinj hP hL hc delta_neighborhood
  obtain ⟨O, hOo, h_identity_fixes_period, hO⟩ := lifted_polynomial (n + 1) X Z A.G U π f hU hπ hf.1 ⟨z₀, hz₀, hfz₀⟩
  have has_deriv_at_smul_single := f_is_additive.line n
  refine ((has_deriv_at_smul_single.2.2.1 O hOo h_identity_fixes_period).and_eventually (has_deriv_at_smul_single.2.2.2.2.2 X U hU.1)).mono ?_
  rintro l ⟨⟨s, hs⟩, homogeneous_submodule_as_span, -, -, infimum_related_value, -, h_cong_lift, -, -⟩
  have hsum : growth_bound_condition_order_weight_and_properties (U.line_chart l) π f L := by
    refine ⟨pullback_property_preserved_under_transition frame U π l hU.1 hπ hf.1, ?_⟩
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨C, fun x hx => hC x hx.1⟩
  refine to_multilinear_map d A X Z (U.line_chart l) y π ι f L homogeneous_submodule_as_span ⟨h_trans_basis_2.1, h_trans_basis_2.2.1, fun i => infimum_related_value _ (h_trans_basis_2.2.2 i)⟩ hP
    (h_cong_lift L (implies_valuation_dimension_and_covering_bounds hL)) hsum ⟨s, ?_, fun x hx => (hO _ hs).2 x (mem_domain_chart_transition hx)⟩
  show MvPolynomial.eval (frame_point_map s) (U.line_chart l).Δ ≠ 0
  rw [eval_delta_chart_transition]
  exact (hO _ hs).1

end bounded_height_framework.height_bound_conjectures_2.Order

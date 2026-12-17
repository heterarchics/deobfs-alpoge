import Proofs.hypothesis_chain_props

open Set Topology Filter Metric

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

private lemma open_subset_preserves {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → complex_vector_main_multivariable_approximation n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → X}
    (hs : structure_with_polynomial_data.local_section ⟨Ω, p, Δ⟩ O σ) : structure_with_polynomial_data.local_section ⟨Ω', p, Δ⟩ O σ :=
  ⟨hs.1, hs.2.1, fun ζ hζ => ⟨h (hs.2.2 ζ hζ).1, (hs.2.2 ζ hζ).2⟩⟩

private lemma restrict_domain_preserves_property {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → complex_vector_main_multivariable_approximation n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {f : X → ℂ} (hf : structure_with_polynomial_data.polynomial_growth_holomorphic ⟨Ω', p, Δ⟩ f) :
    structure_with_polynomial_data.polynomial_growth_holomorphic ⟨Ω, p, Δ⟩ f := by
  obtain ⟨V_smoothness_transfer, a, C, hC⟩ := hf
  exact ⟨fun O σ hs => V_smoothness_transfer O σ (open_subset_preserves h hs), a, C, fun x hx => hC x (h hx)⟩

private lemma connected_component_is_open_discriminant_height_main (lintegral_tsum_ite_eq_change_of_vars : covering_basic_properties) {X : Type} [TopologicalSpace X] {n : ℕ}
    (p : X → complex_vector_main_multivariable_approximation n) (Δ : MvPolynomial (Fin n) ℂ) (hU : structure_with_polynomial_data.valid_branch_chart ⟨univ, p, Δ⟩) (x : X) :
    IsOpen (connectedComponent x) := by
  have hL := lintegral_tsum_ite_eq_change_of_vars n X ⟨univ, p, Δ⟩ hU
  have hp : Continuous p := continuousOn_univ.mp hL.1
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [connectedComponent_eq hy]
  have hΔ : MvPolynomial.eval (p y) Δ ≠ 0 := hU.2.1 y (mem_univ y)
  have hopen : IsOpen {ζ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ζ Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (p y) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hL.2.2.1 (ball (p y) r) isOpen_ball (convex_ball _ _) hball
  obtain ⟨i, -, hi⟩ := (hbij (p y) (mem_ball_self hr)).surjOn ⟨mem_univ y, rfl⟩
  have hconn : IsPreconnected (σ i '' ball (p y) r) :=
    (convex_ball _ r).isPreconnected.image _ (hσ i).2.1
  have hsub : σ i '' ball (p y) r ⊆ connectedComponent y :=
    hconn.subset_connectedComponent ⟨p y, mem_ball_self hr, hi⟩
  have box_extension_bound := hL.2.2.2.1 (ball (p y) r) (σ i) (hσ i) (p y) (mem_ball_self hr)
  simp only [hi, nhdsWithin_univ] at box_extension_bound
  filter_upwards [box_extension_bound, hp.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))]
    with z hz hzb
  exact hsub ⟨p z, hzb, hz⟩

theorem long_chain_two_unconditional : prop_long_chain_eight_hypotheses := by
  intro f_is_additive existence_of_constant_main h_witness_25 h_witness_40 C_annihilates_derivations computable_tower_composition tower_composition k K ι _ _ _ _ _ n ξ D u hM hξ hD
  obtain ⟨t, Δ, Z, morphism_evaluation_at_points, hu⟩ := existence_of_constant_main k K ι n ξ u hM hξ
  obtain ⟨-, -, hΔ, complex_sign_to_zmod2, -⟩ := h_witness_25 k K n ξ t Δ Z morphism_evaluation_at_points
  obtain ⟨valid_branch_chart_2, ⟨x⟩, infimum_related_value⟩ := h_witness_40 k K n ξ t Δ Z morphism_evaluation_at_points
  have homogeneous_poly_deriv_at_zero := C_annihilates_derivations k K n ξ t Δ Z morphism_evaluation_at_points D hD
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := computable_tower_composition k K n ξ t Δ Z morphism_evaluation_at_points
  have inductive_hyp := tower_composition k K n ξ t Δ Z morphism_evaluation_at_points
  have hL := f_is_additive.lintegral_tsum_ite_eq_change_of_vars n _ _ valid_branch_chart_2
  have hclosed := isClosed_connectedComponent (x := x)
  have hopen := connected_component_is_open_discriminant_height_main f_is_additive.lintegral_tsum_ite_eq_change_of_vars _ _ valid_branch_chart_2 x
  have hsub : connectedComponentIn univ x ⊆ univ := subset_univ _
  refine ⟨adjoin_with_inverted_polynomial ξ t Δ, complex_points_with_data_bundle ξ t Δ (connectedComponentIn univ x), ⟨?_, hL.2.2.2.2.2.2.2 x (mem_univ x), ?_,
    rfl, fun s hs => restrict_domain_preserves_property hsub (infimum_related_value s hs), fun s hs j => ⟨(homogeneous_poly_deriv_at_zero s hs j).1, fun O τ hτ =>
      (homogeneous_poly_deriv_at_zero s hs j).2 O τ (open_subset_preserves hsub hτ)⟩, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, inductive_hyp _ ?_⟩, fun i => ?_⟩
  · exact Subalgebra.fg_def.mpr ⟨_, ((finite_range ξ).insert _).insert _, rfl⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · obtain ⟨S, hS⟩ := hu i
    have hinv : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ adjoin_with_inverted_polynomial ξ t Δ :=
      Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
    have hmem := mul_mem hinv (complex_sign_to_zmod2 S).1
    rwa [hS, inv_mul_cancel_left₀ hΔ] at hmem

end bounded_height_framework.height_bound_conjectures_2.adelic_structure

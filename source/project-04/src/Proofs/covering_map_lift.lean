import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

private lemma covering_map_local_section_exists {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [Nonempty Z] {n : ℕ}
    {Ω : Set X} {π : Z → X} (hπ : IsCoveringMapOn π Ω) (hsurj : ∀ x ∈ Ω, ∃ z, π z = x) {O : Set (complex_vector_main_multivariable_approximation n)}
    (hO : IsOpen O) (hc : Convex ℝ O) {σ : complex_vector_main_multivariable_approximation n → X} (hσ : ContinuousOn σ O) (h_sigma_property : ∀ ξ ∈ O, σ ξ ∈ Ω) :
    ∃ τ : complex_vector_main_multivariable_approximation n → Z, ContinuousOn τ O ∧ ∀ ξ ∈ O, π (τ ξ) = σ ξ := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨poly_family, h_aeval_eq_4⟩
  · exact ⟨fun _ => Classical.arbitrary Z, continuousOn_empty _, fun _ h => h.elim⟩
  have : ContractibleSpace O := hc.contractibleSpace ⟨poly_family, h_aeval_eq_4⟩
  have : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
  obtain ⟨z₀, hz₀⟩ := hsurj _ (h_sigma_property poly_family h_aeval_eq_4)
  let f : C(O, X) := ⟨O.domRestrict σ, hσ.domRestrict⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hπ.existsUnique_continuousMap_lifts f (a₀ := ⟨poly_family, h_aeval_eq_4⟩) hz₀ fun a => h_sigma_property a a.2
  classical
  refine ⟨fun ξ => if h : ξ ∈ O then F ⟨ξ, h⟩ else z₀, ?_, fun ξ hξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext a
    simp [a.2]
  · simp only [hξ, dite_true]
    exact congrFun hF ⟨ξ, hξ⟩

private lemma covering_map_pullback_local_section {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}
    {U : structure_with_polynomial_data X n} {π : Z → X} (hπ : IsCoveringMapOn π U.Ω) (hp : ContinuousOn U.p U.Ω)
    (hloc : ∀ O σ, U.local_section O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) {O : Set (complex_vector_main_multivariable_approximation n)}
    {τ : complex_vector_main_multivariable_approximation n → Z} (hτ : (U.pull π).local_section O τ) {ξ : complex_vector_main_multivariable_approximation n} (hξ : ξ ∈ O) :
    ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z := by
  obtain ⟨hO, h_scaling_factor, hτ⟩ := hτ
  have h₁ : π (τ ξ) ∈ U.Ω := (hτ ξ hξ).1
  have h₂ : U.p (π (τ ξ)) = ξ := (hτ ξ hξ).2
  have hσ : U.local_section O (π ∘ τ) :=
    ⟨hO, hπ.continuousOn.comp h_scaling_factor fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  obtain ⟨e, he, rfl⟩ := hπ.isLocalHomeomorphOn (τ ξ) h₁
  have pi_t_ne_zero : Tendsto e (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝[U.Ω] (e (τ ξ))) :=
    (hπ.continuousAt h₁).continuousWithinAt.tendsto_nhdsWithin fun _ hz => hz
  have existence_special_eigenvector : Tendsto U.p (𝓝[U.Ω] (e (τ ξ))) (𝓝 ξ) := by
    simpa [ContinuousWithinAt, h₂] using hp _ h₁
  have h_embed_fixed : Tendsto (fun z => τ (U.p (e z))) (𝓝[e ⁻¹' U.Ω] (τ ξ)) (𝓝 (τ ξ)) :=
    ((h_scaling_factor.continuousAt (hO.mem_nhds hξ)).tendsto).comp (existence_special_eigenvector.comp pi_t_ne_zero)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds he), h_embed_fixed (e.open_source.mem_nhds he),
    pi_t_ne_zero.eventually (hloc O _ hσ ξ hξ), (existence_special_eigenvector.comp pi_t_ne_zero) (hO.mem_nhds hξ)] with z hz hz' h_separation_2 h_xj_in_o
  exact e.injOn hz' hz h_separation_2

theorem order_local_trivialization_property_order_weight_and_properties_2 : box_condition_implies_local_trivialization_property := by
  intro f_is_additive n X Z G _ _ _ _ U π hU hP
  obtain ⟨hpc, -, hsplit, hloc, -⟩ := f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU
  have h_vf_bound : ∀ O τ, (U.pull π).local_section O τ → U.local_section O (π ∘ τ) := fun O τ ⟨hO, h_scaling_factor, hτ⟩ =>
    ⟨hO, hP.covering.continuousOn.comp h_scaling_factor fun ζ hζ => (hτ ζ hζ).1, fun ζ hζ => ⟨(hτ ζ hζ).1, (hτ ζ hζ).2⟩⟩
  have h_valuation_filtration : ∀ O τ (g : G), (U.pull π).local_section O τ → (U.pull π).local_section O fun ξ => g • τ ξ :=
    fun O τ g ⟨hO, h_scaling_factor, hτ⟩ => ⟨hO, (hP.cont g).comp_continuousOn h_scaling_factor, fun ζ hζ => by
      show π (g • τ ζ) ∈ U.Ω ∧ U.p (π (g • τ ζ)) = ζ
      rw [hP.inv]
      exact hτ ζ hζ⟩
  have hinv : ∀ O τ, (U.pull π).local_section O τ → ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z :=
    fun O τ hτ ξ hξ => covering_map_pullback_local_section hP.covering hpc hloc hτ hξ
  have hlift : ∀ O : Set (complex_vector_main_multivariable_approximation n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
      ∃ τ : Fin U.max_fiber_cardinality → complex_vector_main_multivariable_approximation n → Z, (∀ i, (U.pull π).local_section O (τ i)) ∧
        ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.fiber_of_p ξ) := by
    intro O hO hc hΔ
    obtain ⟨σ, hσ, hbij⟩ := hsplit O hO hc hΔ
    rcases isEmpty_or_nonempty Z with morphism_evaluation_at_points | morphism_evaluation_at_points
    · have sym_implies : U.Ω = ∅ := eq_empty_of_forall_notMem fun x hx => (hP.surj x hx).elim fun z _ => morphism_evaluation_at_points.elim z
      have total_coeff_degree : U.max_fiber_cardinality = 0 := by simp [structure_with_polynomial_data.max_fiber_cardinality, structure_with_polynomial_data.fiber_of_p, sym_implies]
      have : IsEmpty (Fin U.max_fiber_cardinality) := by rw [total_coeff_degree]; infer_instance
      refine ⟨isEmptyElim, isEmptyElim, fun ξ _ => ?_⟩
      rw [structure_with_polynomial_data.fiber_of_p, sym_implies, empty_inter, univ_eq_empty_iff.mpr inferInstance]
      exact bijOn_empty _
    have h := fun i => covering_map_local_section_exists hP.covering hP.surj hO hc (hσ i).2.1 fun ξ hξ => ((hσ i).2.2 ξ hξ).1
    choose τ h_scaling_factor h_tau_prop using h
    refine ⟨τ, fun i => ⟨hO, h_scaling_factor i, fun ξ hξ => ?_⟩, fun ξ hξ => (hbij ξ hξ).congr fun i _ => (h_tau_prop i ξ hξ).symm⟩
    show π (τ i ξ) ∈ U.Ω ∧ U.p (π (τ i ξ)) = ξ
    rw [h_tau_prop i ξ hξ]
    exact (hσ i).2.2 ξ hξ
  refine ⟨hlift, fun O τ hτ => ⟨h_vf_bound O τ hτ, fun g => h_valuation_filtration O τ g hτ, hinv O τ hτ⟩, fun z hz => ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) _ (hU.2.1 (π z) hz)
    obtain ⟨τ, hτ, hbij⟩ := hlift _ Metric.isOpen_ball (convex_ball _ r) fun ξ hξ => hball hξ
    obtain ⟨i, -, hi⟩ := (hbij _ (Metric.mem_ball_self hr)).surjOn ⟨hz, rfl⟩
    have hi' : π (τ i (U.p (π z))) = π z := hi
    obtain ⟨g, hg, -⟩ := hP.trans (τ i (U.p (π z))) z (by rw [hi']; exact hz) hi'.symm
    exact ⟨_, _, h_valuation_filtration _ _ g (hτ i), Metric.mem_ball_self hr, hg⟩
  · intro O τ O' τ' ξ hτ hτ' hξ neg_varpi_le_xi heq
    obtain ⟨g, hg, -⟩ := hP.trans (τ ξ) (τ' ξ) (hτ.2.2 ξ hξ).1 heq
    have h_mem_graded_ideal := h_valuation_filtration O τ g hτ
    have ht : Tendsto (fun ζ => g • τ ζ) (𝓝 ξ) (𝓝[π ⁻¹' U.Ω] (τ' ξ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hg ▸ (h_mem_graded_ideal.2.1.continuousAt (h_mem_graded_ideal.1.mem_nhds hξ)).tendsto, ?_⟩
      filter_upwards [h_mem_graded_ideal.1.mem_nhds hξ] with ζ hζ using (h_mem_graded_ideal.2.2 ζ hζ).1
    refine ⟨g, ?_⟩
    filter_upwards [ht.eventually (hinv O' τ' hτ' ξ neg_varpi_le_xi), h_mem_graded_ideal.1.mem_nhds hξ] with ζ h₁ hζ
    have h₂ : U.p (π (g • τ ζ)) = ζ := (h_mem_graded_ideal.2.2 ζ hζ).2
    rwa [h₂] at h₁

end bounded_height_framework.height_bound_conjectures_2.Order

import Proofs.discriminant_height_main

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

variable {X : Type} {n : ℕ}

private theorem indicator_preserves_integrability [TopologicalSpace X] {U : structure_with_polynomial_data X n} {f : X → ℂ} (hf : U.monodromy_around_circle f) : U.monodromy_around_circle (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp [Function.comp, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private theorem set_of_bounded_functions_is_compact (Ω : Set X) (w : X → ℝ) :
    IsCompact {f : X → ℂ | ∀ x, (x ∈ Ω → ‖f x‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → f x = 0)} := by
  have hpi : {f : X → ℂ | ∀ x, (x ∈ Ω → ‖f x‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → f x = 0)} =
      Set.pi univ fun x => {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} := by
    ext f; simp
  rw [hpi]
  refine isCompact_univ_pi fun x => ?_
  by_cases hx : x ∈ Ω
  · have h_set_eq_singleton : {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} = {z : ℂ | ‖z‖ ^ 2 ≤ w x} := by
      ext z; simp [hx]
    rw [h_set_eq_singleton]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := √(w x))).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff, ← abs_norm]
    exact Real.abs_le_sqrt hz
  · have h_set_eq_singleton : {z : ℂ | (x ∈ Ω → ‖z‖ ^ 2 ≤ w x) ∧ (x ∉ Ω → z = 0)} = {0} := by
      ext z; simp [hx]
    rw [h_set_eq_singleton]
    exact isCompact_singleton

theorem closure_limit_bundle_property : closure_limit_bundle_implies_extension := by
  classical
  intro f_is_additive n X _ U φ G A C hU hφ hG hA h_compact_support_exists x₀ hx₀
  obtain ⟨x_property, h_x_zero⟩ := hx₀
  set W := Submodule.span ℂ (U.bounded_function_subalgebra φ)
  have h_w_bounded_set : (W : Set (X → ℂ)) = U.bounded_function_subalgebra φ := (f_is_additive.mass n X U hU).2.2.1 φ
  have : FiniteDimensional ℂ W := ((f_is_additive.chart_growth_finiteness n X U hU).2 φ hφ).2.1
  have hcont : ∀ f, U.monodromy_around_circle f → ContinuousOn f U.Ω := (f_is_additive.lintegral_tsum_ite_eq_change_of_vars n X U hU).2.2.2.2.2.1
  choose! f hfhol h_holomorphic_prop hfG using h_compact_support_exists
  set F : X → X → ℂ := fun x => U.Ω.indicator (f x)
  have h_remaining_4 : ∀ x ∈ A, F x ∈ W := fun x hx => Submodule.subset_span
    ⟨indicator_preserves_integrability (hfhol x hx), fun y hy => Set.indicator_of_notMem hy _,
      C, fun y hy => by simp only [F, Set.indicator_of_mem hy]; exact h_holomorphic_prop x hx y hy⟩
  have : (𝓝[A] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h_x_zero
  set u := Ultrafilter.of (𝓝[A] x₀)
  have hu : (u : Filter X) ≤ 𝓝[A] x₀ := Ultrafilter.of_le _
  have h_u_leq_abs_a : ∀ᶠ x in (u : Filter X), x ∈ A := hu self_mem_nhdsWithin
  have h_tendsto_sum : (u : Filter X) ≤ 𝓝[U.Ω] x₀ := hu.trans (nhdsWithin_mono _ hA)
  obtain ⟨g, h_le_add, hg⟩ := (set_of_bounded_functions_is_compact U.Ω fun y => C * Real.exp (φ y)).ultrafilter_le_nhds
    (u.map F) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact h_u_leq_abs_a.mono fun x hx y => ⟨fun hy => by simp only [F, Set.indicator_of_mem hy]; exact h_holomorphic_prop x hx y hy,
        fun hy => Set.indicator_of_notMem hy _⟩)
  have hFg : Tendsto F u (𝓝 g) := by rwa [Ultrafilter.coe_map] at hg
  have h_monomial_in : g ∈ W := (Submodule.closed_of_finiteDimensional W).mem_of_tendsto hFg (h_u_leq_abs_a.mono h_remaining_4)
  set F' : X → W := fun x => if hx : x ∈ A then ⟨F x, h_remaining_4 x hx⟩ else 0
  have hF' : Tendsto F' u (𝓝 ⟨g, h_monomial_in⟩) := by
    refine tendsto_subtype_rng.2 (hFg.congr' (h_u_leq_abs_a.mono fun x hx => ?_))
    simp [F', hx]
  set b := Module.finBasis ℂ W
  have exp_nilpotent_intertiner : ∀ (h : W) (y : X), (h : X → ℂ) y = ∑ i, b.equivFun h i * (b i : X → ℂ) y := by
    intro h y
    have hsum := congrArg (fun k : W => (k : X → ℂ) y) (b.sum_equivFun h)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
    exact hsum.symm
  have hc : Continuous b.equivFun := LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap
  have hdiag : Tendsto (fun x => ((F' x : W) : X → ℂ) x) u (𝓝 (g x₀)) := by
    have hsum : Tendsto (fun x => ∑ i, b.equivFun (F' x) i * (b i : X → ℂ) x) u
        (𝓝 (∑ i, b.equivFun ⟨g, h_monomial_in⟩ i * (b i : X → ℂ) x₀)) := by
      refine tendsto_finsetSum _ fun i _ => Tendsto.mul ?_ ?_
      · exact ((continuous_apply i).comp hc).continuousAt.tendsto.comp hF'
      · have main_hypothesis_chain_two_unconditional : (b i : X → ℂ) ∈ U.bounded_function_subalgebra φ := h_w_bounded_set ▸ (b i).2
        exact ((hcont _ main_hypothesis_chain_two_unconditional.1) x₀ x_property).tendsto.mono_left h_tendsto_sum
    rw [show g x₀ = _ from exp_nilpotent_intertiner ⟨g, h_monomial_in⟩ x₀]
    exact hsum.congr fun x => (exp_nilpotent_intertiner _ _).symm
  refine ⟨g, (show g ∈ U.bounded_function_subalgebra φ from h_w_bounded_set ▸ h_monomial_in).1, fun x hx => (h_le_add x).1 hx, ?_⟩
  have h_aeval_ne_zero_3 : Tendsto G u (𝓝 (G x₀)) := (hG x₀ x_property).tendsto.mono_left h_tendsto_sum
  have hsq : Tendsto (fun x => ‖((F' x : W) : X → ℂ) x‖ ^ 2) u (𝓝 (‖g x₀‖ ^ 2)) := hdiag.norm.pow 2
  refine le_of_tendsto_of_tendsto h_aeval_ne_zero_3 hsq (h_u_leq_abs_a.mono fun x hx => ?_)
  simp only [F', dite_eq_left, hx, F, Set.indicator_of_mem (hA hx)]
  exact hfG x hx

end bounded_height_framework.height_bound_conjectures_2.adelic_structure

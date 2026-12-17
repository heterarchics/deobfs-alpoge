import Proofs.quadratic_form_vanishing
import Proofs.homogeneous_cone_polynomial
import Proofs.linear_form_homogeneous_poly
import Proofs.analytic_height_inequality

namespace multivariable_power_series_bounds

open MvPolynomial Filter Topology

namespace System

variable {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} {X : System σ ι S B} {χ : γ → ι}

private def system_eval_scaled (X : System σ ι S B) (s : S) (x : ℂ × (σ → ℂ)) : ι → ℂ := x.1 • X.value s x.2

private theorem ideal_element_has_nonvanishing_rep {p : ι → ℂ} (hp : p ∈ X.span_set) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ system_eval_scaled X s x = p := by
  obtain ⟨s, ξ, hξ, c, hc, rfl⟩ := hp
  obtain ⟨s', index_map_x, neg_varpi_le_xi, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', index_map_x), mul_ne_zero hc hc', neg_varpi_le_xi, by rw [system_eval_scaled, h, smul_smul]⟩

private theorem system_eval_analytic (s : S) {x : ℂ × (σ → ℂ)} (hx : x.2 ∈ X.domain) : AnalyticAt ℂ (system_eval_scaled X s) x :=
  analyticAt_fst.smul ((X.analytic_on_h_congruence s _ hx).comp analyticAt_snd)

private theorem system_eval_locally_in_ideal {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0) (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, system_eval_scaled X s z ∈ X.span_set := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using ⟨s, z.2, h2, z.1, h1, rfl⟩

private theorem ideal_element_has_regular_function_rep (hX : X.injectivity_condition id) (hχ : X.system_compactness_condition χ) :
    ∀ p ∈ X.span_set, ∃ (φ : ℂ × (σ → ℂ) → ι → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.span_set) ∧ ∀ v, fderiv ℂ φ e v = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := ideal_element_has_nonvanishing_rep hp
  have hd := X.h_reduced_subset hξ
  refine ⟨system_eval_scaled X s, (c, ξ), system_eval_analytic s hd, rfl, system_eval_locally_in_ideal hc hd, ?_⟩
  rintro ⟨a, w⟩ boolean_component_weight
  have hg := (X.analytic_on_h_congruence s _ hd).differentiableAt.hasFDerivAt
  have hφ := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).smul (hg.comp (c, ξ) hasFDerivAt_snd)
  have hrel : c • fderiv ℂ (X.value s) ξ w + a • X.value s ξ = 0 := by
    rw [show fderiv ℂ (system_eval_scaled X s) (c, ξ) = _ from hφ.fderiv] at boolean_component_weight
    simpa using boolean_component_weight
  have hw : w = 0 := hX s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    refine (hasDerivAt_pi.1 (hg.comp_hasDerivAt_of_eq 0 hl (by simp)) l).congr_deriv ?_
    have hc' : c ≠ 0 := hc
    have e : c * fderiv ℂ (X.value s) ξ w l + a * X.value s ξ l = 0 := congrFun hrel l
    rw [id]
    field_simp
    linear_combination e
  obtain ⟨K, -, -, h1, h2⟩ := hχ s 1 one_pos
  have h0 : X.value s ξ ≠ 0 := fun h => h1 ξ (h2 ξ hξ fun _ => by simp [h]) h
  have ha : a = 0 := by simpa [hw, h0] using hrel
  rw [ha, hw, Prod.mk_zero_zero]

private theorem character_closure_membership [Finite γ] [Nonempty γ] (hχ : X.system_compactness_condition χ) :
    ∀ p ∈ closure X.span_set, (∀ c, p (χ c) ≠ 0) → p ∈ X.span_set := by
  intro p hp h0
  obtain ⟨δ, hδ, h_delta_in_p_2⟩ : ∃ δ > (0 : ℝ), ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := by
    have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := eventually_all.2 fun c =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h0 c)
    exact ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin (f := 𝓝[>] 0)).exists.imp fun _ k => ⟨k.2, k.1⟩
  choose K hK hd h1 h2 using fun s => hχ s δ hδ
  choose m hm minpoly_nat_degree_ne_zero using fun s => (hK s).exists_forall_le' ((X.analytic_on_h_congruence s).continuousOn.mono (hd s)).norm
    fun ξ hξ => norm_pos_iff.2 (h1 s ξ hξ)
  have hU : IsOpen ((⋂ c, {q : ι → ℂ | δ * ‖q‖ < ‖q (χ c)‖}) ∩ {q | ‖q‖ < ‖p‖ + 1}) :=
    (isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hT : IsCompact (⋃ s, system_eval_scaled X s '' (Metric.closedBall 0 ((‖p‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (system_eval_analytic s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨Set.mem_iInter.2 h_delta_in_p_2, lt_add_one ‖p‖⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact ⟨s, x.2, hd s hx.2, x.1, left_ne_zero_of_mul (h0 (Classical.arbitrary γ)), rfl⟩
  · rintro q ⟨⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := ideal_element_has_nonvanishing_rep hq
    have hxK := h2 s _ hx fun c => by
      have k : δ * ‖x.1 • X.value s x.2‖ < ‖x.1 * X.value s x.2 (χ c)‖ := Set.mem_iInter.1 integral_valued_implies_bounded_denominator c
      rw [norm_smul, norm_mul, mul_left_comm] at k
      exact le_of_mul_le_mul_left k.le (norm_pos_iff.2 hc)
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (minpoly_nat_degree_ne_zero s _ hxK) (norm_nonneg _)).trans
      ((norm_smul x.1 (X.value s x.2)).ge.trans (le_of_lt norm_inv_two_rat_le_one))

private theorem local_vanishing_implies_global (G : MvPolynomial ι ℂ) :
    ∀ p ∈ X.span_set, (∀ᶠ q in 𝓝[X.span_set] p, eval q G = 0) → ∀ q ∈ X.span_set, eval q G = 0 := by
  rintro p hp hG _ ⟨s', ζ, hζ, d, -, rfl⟩
  obtain ⟨s, x, hc, hx, rfl⟩ := ideal_element_has_nonvanishing_rep hp
  obtain ⟨ξ, hξ, c, -, h⟩ := X.conjugate s' s ζ hζ
  have hd := X.h_reduced_subset hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (system_eval_scaled X s x) G) (Set.univ ×ˢ X.domain) := fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (system_eval_analytic s hx.2)
  rw [h, smul_smul]
  change eval (system_eval_scaled X s (d * c, ξ)) G = 0
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(system_eval_analytic s hd).continuousAt, system_eval_locally_in_ideal hc hd⟩).eventually hG)
    (Set.mk_mem_prod (Set.mem_univ (d * c)) hξ)

end System

theorem System.span_source_in_set {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B)
    (hX : X.injectivity_condition id) {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → ι} (hχ : X.system_compactness_condition χ) {p : ι → ℂ}
    (h₀ : ∀ c, p (χ c) ≠ 0) (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous (complexity_bound_B B) →
      (∀ q ∈ X.span_set, eval q G = 0) → eval p G = 0) : p ∈ X.span_set := by
  have ne (c : γ) : ∃ q ∈ X.span_set, q (χ c) ≠ 0 := by
    by_contra h
    push Not at h
    have r : complexity_bound_B B ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    have k := hp (MvPolynomial.X (χ c) ^ complexity_bound_B B) (isHomogeneous_X_pow _ _) fun q hq => by simp [h q hq, r]
    simp [h₀ c] at k
  obtain ⟨w, hw⟩ := existence_of_linear_map_with_homogeneous_zero_set (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := complexity_bound_B B) (T := X.span_set) (by
      rintro _ ⟨s, ξ, hξ, c, hc, rfl⟩ d hd
      exact ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, smul_smul _ _ _⟩)
    (ideal_element_has_regular_function_rep hX hχ) ne (character_closure_membership hχ) local_vanishing_implies_global (existence_nonzero_homogeneous_vanishing_polynomial_multivariable_power_series_bounds σ ι S B X)
  exact character_closure_membership hχ p
    (closure_membership_via_homogeneous_vanishing hw (fun e => h₀ (Classical.arbitrary γ) (congrFun e _)) hp) h₀

end multivariable_power_series_bounds

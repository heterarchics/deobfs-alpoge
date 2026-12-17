import Proofs.mv_power_series_system

namespace multivariable_power_series_bounds.System

open MvPolynomial Filter Topology

variable {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} {X : System σ ι S B}
  {y : κ → ι} {f : ι}

def subset_cone_is_cone (X : System σ ι S B) (y : κ → ι) (f : ι) : Set (Option κ → ℂ) :=
  (fun p o => p (o.elim f y)) '' X.span_set

private def adjoin_subalgebra (X : System σ ι S B) (y : κ → ι) (f : ι) (s : S) (x : ℂ × (σ → ℂ)) : Option κ → ℂ :=
  fun o => x.1 * X.value s x.2 (o.elim f y)

omit [Fintype κ] in
private theorem scaled_eval_in_image {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0) (hx : x.2 ∈ X.domain) :
    adjoin_subalgebra X y f s x ∈ X.subset_cone_is_cone y f :=
  ⟨x.1 • X.value s x.2, ⟨s, x.2, hx, x.1, h0, rfl⟩, rfl⟩

omit [Fintype κ] in
private theorem exists_scaling_with_height_bound {p : Option κ → ℂ} (hp : p ∈ X.subset_cone_is_cone y f) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ adjoin_subalgebra X y f s x = p := by
  obtain ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ := hp
  obtain ⟨s', index_map_x, neg_varpi_le_xi, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', index_map_x), mul_ne_zero hc hc', neg_varpi_le_xi, funext fun o => by simp [adjoin_subalgebra, h, mul_assoc]⟩

omit [Fintype κ] in
private theorem image_decomposition_any_s {p : Option κ → ℂ} (hp : p ∈ X.subset_cone_is_cone y f) (s' : S) :
    ∃ x : ℂ × (σ → ℂ), x.2 ∈ X.domain ∧ adjoin_subalgebra X y f s' x = p := by
  obtain ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩ := hp
  obtain ⟨index_map_x, neg_varpi_le_xi, c', -, h⟩ := X.conjugate s s' ξ hξ
  exact ⟨(c * c', index_map_x), neg_varpi_le_xi, funext fun o => by simp [adjoin_subalgebra, h, mul_assoc]⟩

private theorem scaled_eval_analytic (cone_eval_polynomial_analytic : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (s : S) {x : ℂ × (σ → ℂ)}
    (hx : x.2 ∈ X.domain) : AnalyticAt ℂ (adjoin_subalgebra X y f s) x :=
  AnalyticAt.pi fun o => analyticAt_fst.mul
    ((analyticAt_pi_iff.1 (cone_eval_polynomial_analytic s _ hx) (o.elim f y)).comp analyticAt_snd)

omit [Fintype κ] in
private theorem scaled_eval_locally_in_image {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0) (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, adjoin_subalgebra X y f s z ∈ X.subset_cone_is_cone y f := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using scaled_eval_in_image h1 h2

private theorem scaled_eval_norm_composition (s : S) (x : ℂ × (σ → ℂ)) :
    ‖adjoin_subalgebra X y f s x ∘ some‖ = ‖x.1‖ * ‖X.value s x.2 ∘ y‖ :=
  norm_smul x.1 (X.value s x.2 ∘ y)

omit [Fintype κ] in
private theorem scaled_eval_at_none (s : S) (x : ℂ × (σ → ℂ)) :
    ‖adjoin_subalgebra X y f s x none‖ = ‖x.1‖ * ‖X.value s x.2 f‖ :=
  norm_mul _ _

private theorem compactness_condition.ne_zero_of_equiv (hf : X.compactness_condition y f) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    X.value s ξ ∘ y ≠ 0 := fun h => by
  obtain ⟨K, -, -, h1, h2⟩ := hf s 1 one_pos
  exact h1 ξ (h2 ξ hξ (by simp [h])) h

private theorem compact_lower_bound (cone_eval_polynomial_analytic : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (s : S) {K : Set (σ → ℂ)}
    (hK : IsCompact K) (hd : K ⊆ X.domain) (h : ∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) :
    ∃ m > (0 : ℝ), ∀ ξ ∈ K, m ≤ ‖X.value s ξ ∘ y‖ :=
  hK.exists_forall_le' (continuousOn_pi.2 fun l =>
    continuousOn_pi.1 ((cone_eval_polynomial_analytic s).continuousOn.mono hd) (y l)).norm fun ξ hξ => norm_pos_iff.2 (h ξ hξ)

theorem local_analytic_section_existence_System (cone_eval_polynomial_analytic : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hy : X.injectivity_condition y) {j : ι}
    (hf : X.compactness_condition y j) :
    ∀ p ∈ X.subset_cone_is_cone y f, ∃ (φ : ℂ × (σ → ℂ) → Option κ → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.subset_cone_is_cone y f) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := exists_scaling_with_height_bound hp
  have hd := X.h_reduced_subset hξ
  refine ⟨adjoin_subalgebra X y f s, (c, ξ), scaled_eval_analytic cone_eval_polynomial_analytic s hd, rfl, scaled_eval_locally_in_image hc hd, ?_⟩
  rintro ⟨a, w⟩ boolean_component_weight
  have hg : ∀ i, HasFDerivAt (fun z => X.value s z i) (fderiv ℂ (fun z => X.value s z i) ξ) ξ := fun i =>
    (analyticAt_pi_iff.1 (cone_eval_polynomial_analytic s _ hd) i).differentiableAt.hasFDerivAt
  have hφ := hasFDerivAt_pi.2 fun o : Option κ => (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).mul
    ((hg (o.elim f y)).comp (c, ξ) hasFDerivAt_snd)
  have hrel : ∀ l, c * fderiv ℂ (fun z => X.value s z (y l)) ξ w + X.value s ξ (y l) * a = 0 := fun l => by
    have := congrFun boolean_component_weight l
    rw [show fderiv ℂ (adjoin_subalgebra X y f s) (c, ξ) = _ from hφ.fderiv] at this
    simpa using this
  have hw : w = 0 := hy s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    have := (hg (y l)).comp_hasDerivAt_of_eq 0 hl (by simp)
    have hc' : c ≠ 0 := hc
    refine this.congr_deriv ?_
    field_simp
    linear_combination hrel l
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (hf.ne_zero_of_equiv s hξ)
  have ha : a = 0 := by simpa [hw, show X.value s ξ (y l) ≠ 0 from hl] using hrel l
  rw [ha, hw, Prod.mk_zero_zero]

theorem exists_gaussian_embedding (cone_eval_polynomial_analytic : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hy : X.injectivity_condition y) (hf : X.compactness_condition y f) :
    ∀ p ∈ X.subset_cone_is_cone y f, ∃ (φ : ℂ × (σ → ℂ) → Option κ → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.subset_cone_is_cone y f) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 :=
  local_analytic_section_existence_System cone_eval_polynomial_analytic hy hf

theorem closure_membership_nonvanishing (cone_eval_polynomial_analytic : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (o : Option κ)
    (hf : X.compactness_condition y (o.elim f y)) : ∀ p ∈ closure (X.subset_cone_is_cone y f), p o ≠ 0 → p ∈ X.subset_cone_is_cone y f := by
  intro p hp h0
  have hn := norm_pos_iff.2 h0
  obtain ⟨δ, hδ, h_delta_in_p_2⟩ : ∃ δ > (0 : ℝ), δ * ‖p ∘ some‖ < ‖p o‖ :=
    ⟨‖p o‖ / (‖p ∘ some‖ + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
  choose K hK hd h1 h2 using fun s => hf s δ hδ
  choose m hm minpoly_nat_degree_ne_zero using fun s => compact_lower_bound cone_eval_polynomial_analytic s (hK s) (hd s) (h1 s)
  have hcont : Continuous fun q : Option κ → ℂ => ‖q ∘ some‖ :=
    (continuous_pi fun l => continuous_apply (some l)).norm
  have hU : IsOpen {q : Option κ → ℂ | δ * ‖q ∘ some‖ < ‖q o‖ ∧ ‖q ∘ some‖ < ‖p ∘ some‖ + 1} :=
    (isOpen_lt (continuous_const.mul hcont) (continuous_apply o).norm).inter (isOpen_lt hcont continuous_const)
  have hT : IsCompact (⋃ s, adjoin_subalgebra X y f s '' (Metric.closedBall 0 ((‖p ∘ some‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (scaled_eval_analytic cone_eval_polynomial_analytic s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨h_delta_in_p_2, lt_add_one _⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact scaled_eval_in_image (left_ne_zero_of_mul h0) (hd s hx.2)
  · rintro q ⟨⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := exists_scaling_with_height_bound hq
    rw [scaled_eval_norm_composition] at integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one
    rw [adjoin_subalgebra, norm_mul, mul_left_comm] at integral_valued_implies_bounded_denominator
    have hxK := h2 s _ hx (le_of_mul_le_mul_left integral_valued_implies_bounded_denominator.le (norm_pos_iff.2 hc))
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (minpoly_nat_degree_ne_zero s _ hxK) (norm_nonneg _)).trans norm_inv_two_rat_le_one.le

theorem closure_membership_nonzero_at_none (cone_eval_polynomial_analytic : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hf : X.compactness_condition y f) :
    ∀ p ∈ closure (X.subset_cone_is_cone y f), p none ≠ 0 → p ∈ X.subset_cone_is_cone y f :=
  closure_membership_nonvanishing cone_eval_polynomial_analytic none hf

theorem uniform_bound_exists_multivariable_power_series_bounds (cone_eval_polynomial_analytic : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hf : X.compactness_condition y f) :
    ∃ C : ℝ, ∀ p ∈ X.subset_cone_is_cone y f, ‖p none‖ ≤ C * ‖p ∘ some‖ := by
  have key : ∀ s, ∃ C : ℝ, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖ := fun s => by
    obtain ⟨K, hK, hd, h1, h2⟩ := hf s 1 one_pos
    obtain ⟨m, hm, minpoly_nat_degree_ne_zero⟩ := compact_lower_bound cone_eval_polynomial_analytic s hK hd h1
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuousOn_pi.1 ((cone_eval_polynomial_analytic s).continuousOn.mono hd) f)
    refine ⟨max 1 (|C| / m), fun ξ hξ => ?_⟩
    by_cases h : 1 * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖
    · have h2_applied_2 := h2 ξ hξ h
      calc ‖X.value s ξ f‖ ≤ |C| / m * m := by
            rw [div_mul_cancel₀ _ hm.ne']; exact (hC ξ h2_applied_2).trans (le_abs_self C)
        _ ≤ _ := mul_le_mul (le_max_right _ _) (minpoly_nat_degree_ne_zero ξ h2_applied_2) hm.le (by positivity)
    · exact (not_le.1 h).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  choose C hC using key
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨D, fun p hp => ?_⟩
  obtain ⟨s, x, -, hx, rfl⟩ := exists_scaling_with_height_bound hp
  rw [scaled_eval_norm_composition, scaled_eval_at_none, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hC s _ hx).trans
    (mul_le_mul_of_nonneg_right (hD ⟨s, rfl⟩) (norm_nonneg _))) (norm_nonneg _)

theorem zero_set_closed_on_analytic_system (cone_eval_polynomial_analytic : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (G : MvPolynomial (Option κ) ℂ) :
    ∀ p ∈ X.subset_cone_is_cone y f, (∀ᶠ q in 𝓝[X.subset_cone_is_cone y f] p, eval q G = 0) → ∀ q ∈ X.subset_cone_is_cone y f, eval q G = 0 := by
  intro p hp hG q hq
  obtain ⟨s, x, hc, hx, rfl⟩ := exists_scaling_with_height_bound hp
  obtain ⟨z, hz, rfl⟩ := image_decomposition_any_s hq s
  have hd := X.h_reduced_subset hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (adjoin_subalgebra X y f s x) G) (Set.univ ×ˢ X.domain) := fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (scaled_eval_analytic cone_eval_polynomial_analytic s hx.2)
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(scaled_eval_analytic cone_eval_polynomial_analytic s hd).continuousAt, scaled_eval_locally_in_image hc hd⟩).eventually hG) ⟨Set.mem_univ _, hz⟩

end multivariable_power_series_bounds.System

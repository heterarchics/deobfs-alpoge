import Proofs.order_weight_cocycle_props

noncomputable section

open Set Filter Topology Metric

namespace bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

variable {n : ℕ} {X Z G : Type} [Group G] [MulAction G Z]

private def limit_under_filter (u : Filter ℕ) (k : ℕ → G) (s : ℕ → Z → ℂ) (z : Z) : ℂ :=
  limUnder u fun j => s j (k j • z)

private theorem tendsto_limit_under_filter {U : structure_with_polynomial_data X n} {π : Z → X} {L : X → ℝ} {C : ℝ} {s : ℕ → Z → ℂ}
    (hb : ∀ᶠ j in atTop, ∀ (k : G) z, π z ∈ U.Ω → ‖s j (k • z)‖ ^ 2 ≤ C * Real.exp (L (π z)))
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) (k : ℕ → G) {z : Z} (hz : π z ∈ U.Ω) :
    Tendsto (fun j => s j (k j • z)) u (𝓝 (limit_under_filter u k s z)) := by
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) (Real.sqrt (C * Real.exp (L (π z))))).ultrafilter_le_nhds
    (u.map fun j => s j (k j • z)) (by
      rw [Ultrafilter.coe_map]
      refine tendsto_principal.2 (Filter.Eventually.mono (hu hb) fun j hj => ?_)
      rw [mem_closedBall_zero_iff, ← abs_norm]
      exact Real.abs_le_sqrt (hj (k j) z hz))
  exact tendsto_nhds_limUnder ⟨a, by rw [Tendsto, ← Ultrafilter.coe_map]; exact ha⟩

variable [TopologicalSpace X] [TopologicalSpace Z]

private theorem differentiable_limit_composition (hF : order_local_trivialization_property_order_weight_and_properties_3) (hM : differentiable_limit_theorem) {U : structure_with_polynomial_data X n} {π : Z → X}
    {L : X → ℝ} {C : ℝ} {s : ℕ → Z → ℂ} (hU : U.valid_branch_chart) (hπ : covering_group_action G π U.Ω) (hL : ContinuousOn L U.Ω)
    (hs : ∀ j, (U.pull π).holomorphic_on_chart (s j))
    (hb : ∀ᶠ j in atTop, ∀ (k : G) z, π z ∈ U.Ω → ‖s j (k • z)‖ ^ 2 ≤ C * Real.exp (L (π z)))
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) (k : ℕ → G) {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → Z}
    (hσ : (U.pull π).local_section O σ) :
    DifferentiableOn ℂ (limit_under_filter u k s ∘ σ) O ∧
      TendstoLocallyUniformlyOn (fun j ξ => s j (k j • σ ξ)) (limit_under_filter u k s ∘ σ) u O := by
  have h_closed_bound := (hF n X Z G U π hU hπ).2.1 O σ hσ
  have hmem : ∀ ξ ∈ O, π (σ ξ) ∈ U.Ω := fun ξ hξ => (hσ.2.2 ξ hξ).1
  have hcont : ContinuousOn (fun ξ => L (π (σ ξ))) O := hL.comp h_closed_bound.1.2.1 fun ξ hξ => hmem ξ hξ
  refine hM n O u _ _ (Ultrafilter.neBot u) hσ.1 (fun j => hs j O _ (h_closed_bound.2.1 (k j))) ?_ ?_
  · intro y hy
    have aeval_height_bound_height_valuation_bounds : ∀ᶠ ξ in 𝓝 y, ξ ∈ O ∧ L (π (σ ξ)) < L (π (σ y)) + 1 := by
      filter_upwards [hσ.1.mem_nhds hy,
        (hcont.continuousAt (hσ.1.mem_nhds hy)).eventually (gt_mem_nhds (lt_add_one _))] with ξ h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 aeval_height_bound_height_valuation_bounds
    refine ⟨r, hr, Real.sqrt (|C| * Real.exp (L (π (σ y)) + 1)), ?_⟩
    filter_upwards [hu hb] with j hj ξ hξ
    obtain ⟨h_ball_exists, h_ball_bound_5⟩ := hball ξ hξ
    rw [← abs_norm]
    refine Real.abs_le_sqrt ?_
    calc ‖s j (k j • σ ξ)‖ ^ 2 ≤ C * Real.exp (L (π (σ ξ))) := hj _ _ (hmem ξ h_ball_exists)
      _ ≤ |C| * Real.exp (L (π (σ y)) + 1) :=
        mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 h_ball_bound_5.le) (Real.exp_pos _).le (abs_nonneg C)
  · intro y hy
    exact tendsto_limit_under_filter hb u hu k (hmem y hy)

theorem main_theorem_17 : order_prop_4_section_nonvanishing := by
  intro _ hF hM n X Z G _ _ _ _ U π L K C c s hU hπ hL hK hc hs hA delta_neighborhood
  have hb : ∀ᶠ j in atTop, ∀ (k : G) z, π z ∈ U.Ω → ‖s j (k • z)‖ ^ 2 ≤ C * Real.exp (L (π z)) :=
    (hA {1}).mono fun j hj k z hz => by simpa using hj k z hz
  have := Filter.frequently_iff_neBot.1 delta_neighborhood
  let u : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {j | ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K ∧ c ≤ ‖s j z‖})
  have hu : (u : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hS : ∀ᶠ j in (u : Filter ℕ), ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K ∧ c ≤ ‖s j z‖ :=
    Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
  obtain ⟨j₀, z₀, -⟩ := hS.exists
  have : Nonempty Z := ⟨z₀⟩
  choose! w hw using fun j (hj : ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K ∧ c ≤ ‖s j z‖) => hj
  have w_in_s := hS.mono fun j hj => hw j hj
  obtain ⟨poly_family, h_le_nhds, h_aeval_eq_4⟩ := hK.1.ultrafilter_le_nhds (u.map fun j => U.p (π (w j))) (by
    rw [Ultrafilter.coe_map]
    exact tendsto_principal.2 (w_in_s.mono fun j hj => hj.2.1))
  have hlim : Tendsto (fun j => U.p (π (w j))) u (𝓝 poly_family) := by
    rw [Tendsto, ← Ultrafilter.coe_map]; exact h_aeval_eq_4
  have hopen : IsOpen {ξ : complex_vector_main_multivariable_approximation n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen poly_family (hK.2 poly_family h_le_nhds)
  obtain ⟨τ, hτ, hbij⟩ := (hF n X Z G U π hU hπ).1 (ball poly_family r) isOpen_ball (convex_ball poly_family r)
    fun ξ hξ => hball hξ
  have opaque_X_property_from_group_data : ∀ᶠ j in (u : Filter ℕ), U.p (π (w j)) ∈ ball poly_family r :=
    hlim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
  obtain ⟨i₀, hi₀⟩ : ∃ i, ∀ᶠ j in (u : Filter ℕ), π (τ i (U.p (π (w j)))) = π (w j) := by
    refine Ultrafilter.eventually_exists_iff.1 ?_
    filter_upwards [w_in_s, opaque_X_property_from_group_data] with j hj h_j_eq_comp
    obtain ⟨i, -, hi⟩ := (hbij _ h_j_eq_comp).surjOn (show π (w j) ∈ U.fiber_of_p _ from ⟨hj.1, rfl⟩)
    exact ⟨i, hi⟩
  choose! k hk using fun j (h : π (τ i₀ (U.p (π (w j)))) = π (w j) ∧ U.p (π (w j)) ∈ ball poly_family r) =>
    (hπ.trans _ _ ((hτ i₀).2.2 _ h.2).1 h.1.symm).exists
  obtain ⟨hdiff, hunif⟩ := differentiable_limit_composition hF hM hU hπ hL hs hb u hu k (hτ i₀)
  refine ⟨limit_under_filter u k s, ⟨fun O σ hσ => (differentiable_limit_composition hF hM hU hπ hL hs hb u hu k hσ).1,
    max C 0, fun x hx A hAx => ?_⟩, τ i₀ poly_family, ((hτ i₀).2.2 poly_family (mem_ball_self hr)).1, fun h0 => ?_⟩
  · classical
    rcases A.eq_empty_or_nonempty with rfl | ⟨z₁, hz₁⟩
    · simp only [Finset.sum_empty]
      exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    have hx₁ : π z₁ = x := hAx z₁ hz₁
    have h_pi_z_in_omega : π z₁ ∈ U.Ω := by rwa [hx₁]
    choose! g hg using fun z (hz : z ∈ A) => (hπ.trans z₁ z h_pi_z_in_omega ((hAx z hz).trans hx₁.symm)).exists
    have hinj : Set.InjOn g A := fun z hz z' hz' h => by rw [← hg z hz, ← hg z' hz', h]
    have htend : Tendsto (fun j => ∑ z ∈ A, ‖s j (k j • z)‖ ^ 2) u
        (𝓝 (∑ z ∈ A, ‖limit_under_filter u k s z‖ ^ 2)) :=
      tendsto_finsetSum _ fun z hz =>
        ((tendsto_limit_under_filter hb u hu k (show π z ∈ U.Ω by rw [hAx z hz]; exact hx)).norm).pow 2
    have hle : ∀ᶠ j in (u : Filter ℕ), ∑ z ∈ A, ‖s j (k j • z)‖ ^ 2 ≤ C * Real.exp (L x) := by
      filter_upwards [hu (hA (A.image g))] with j hj
      calc ∑ z ∈ A, ‖s j (k j • z)‖ ^ 2 = ∑ h ∈ A.image g, ‖s j ((k j * h) • z₁)‖ ^ 2 := by
            rw [Finset.sum_image hinj]
            exact Finset.sum_congr rfl fun z hz => by rw [mul_smul, hg z hz]
        _ ≤ C * Real.exp (L (π z₁)) := hj (k j) z₁ h_pi_z_in_omega
        _ = C * Real.exp (L x) := by rw [hx₁]
    exact (le_of_tendsto htend hle).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h_comp_diff : Tendsto (fun j => U.p (π (w j))) u (𝓝[ball poly_family r] poly_family) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, opaque_X_property_from_group_data⟩
    have hconv := hunif.tendsto_comp (hdiff.continuousOn.continuousWithinAt (mem_ball_self hr))
      (mem_ball_self hr) h_comp_diff
    have independent_on_Z : ∀ᶠ j in (u : Filter ℕ), c ≤ ‖s j (k j • τ i₀ (U.p (π (w j))))‖ := by
      filter_upwards [w_in_s, hi₀, opaque_X_property_from_group_data] with j hj hji h_j_eq_comp
      rw [hk j ⟨hji, h_j_eq_comp⟩]
      exact hj.2.2
    have hc' : c ≤ ‖limit_under_filter u k s (τ i₀ poly_family)‖ := ge_of_tendsto hconv.norm independent_on_Z
    rw [h0, norm_zero] at hc'
    exact absurd hc' (not_le.2 hc)

end bounded_height_framework.height_bound_conjectures_2.Order

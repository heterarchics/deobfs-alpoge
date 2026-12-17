import Proofs.box_twist_implication_chain

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open bounded_height_framework.height_bound_conjectures_2.Order
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

section Lemmas
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private lemma finite_support_decomposition_near_point (h_extra_44 : order_one_dim_cover_property) {C : structure_with_polynomial_data X 1} {π : Z → X} (homogeneous_submodule_as_span : C.valid_branch_chart)
    (hpr : covering_group_action G π C.Ω) {t : ℂ} (ht : t ∉ discriminant_zero_set C) : ∃ O ∈ 𝓝 t, ∃ τ : Fin C.max_fiber_cardinality → ℂ → Z,
      (∀ i, local_section_condition (C.pull π) O (τ i)) ∧ ∀ t' ∈ O, ∀ g : X → ℝ, ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t'), g x = ∑ i, g (π (τ i t')) := by
  obtain ⟨-, hfin, homogeneous_submodule_span, -, -⟩ := h_extra_44 X Z G C π homogeneous_submodule_as_span hpr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t ht
  obtain ⟨τ, hτ, hbij⟩ := homogeneous_submodule_span (ball t ε) isOpen_ball (convex_ball t ε) hball
  refine ⟨ball t ε, ball_mem_nhds t hε, τ, hτ, fun t' ht' g => ?_⟩
  rw [← (hbij t' ht').image_eq, finsum_mem_image (hbij t' ht').injOn, finsum_mem_univ,
    finsum_eq_sum_of_fintype]

private lemma continuous_at_fiber_sum (h_extra_44 : order_one_dim_cover_property) {C : structure_with_polynomial_data X 1} {π : Z → X} (homogeneous_submodule_as_span : C.valid_branch_chart)
    (hpr : covering_group_action G π C.Ω) {L : X → ℝ} (hL : ContinuousOn L C.Ω) {t : ℂ} (ht : t ∉ discriminant_zero_set C) :
    ContinuousAt (fun t => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), L x) t := by
  obtain ⟨O, hO, τ, hτ, hsum⟩ := finite_support_decomposition_near_point h_extra_44 homogeneous_submodule_as_span hpr ht
  have hi : ∀ i, ContinuousAt (fun t' => L (π (τ i t'))) t := fun i =>
    (hL.comp (hpr.covering.continuousOn.comp (hτ i).2.1 fun t' ht' => ((hτ i).2.2 t' ht').1)
      fun t' ht' => ((hτ i).2.2 t' ht').1).continuousAt hO
  have hcont : ContinuousAt (fun t' => ∑ i, L (π (τ i t'))) t := tendsto_finsetSum Finset.univ fun i _ => hi i
  exact hcont.congr (eventually_of_mem hO fun t' ht' => (hsum t' ht' L).symm)

end Lemmas

private lemma support_subset_critical_set {X : Type} (C : structure_with_polynomial_data X 1) (L : X → ℝ) (δ c : ℝ) (a : ℂ →₀ ℝ)
    (hcont : ∀ t ∉ discriminant_zero_set C, ContinuousAt (fun t => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), L x) t)
    (ha : ∀ s : complex_vector_main_multivariable_approximation 1, MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.fiber_of_p s, L x -
      (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + squared_norm_sum_main_multivariable_approximation s)| ≤ c) :
    ↑a.support ⊆ discriminant_zero_set C := by
  intro β hβ
  by_contra hr
  have hβ' : β ∈ a.support := hβ
  have h_add_pow_bound : a β ≠ 0 := Finsupp.mem_support_iff.1 hβ'
  have analytic_at_squared_norm : ∀ t : ℂ, squared_norm_sum_main_multivariable_approximation (frame_point_map t) = ‖t‖ ^ 2 := fun t => by simp [squared_norm_sum_main_multivariable_approximation, frame_point_map]
  set E := a.support.erase β with hE
  set f : ℂ → ℝ := fun t => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), L x -
    ((∑ β' ∈ E, a β' * Real.log (‖t - β'‖ ^ 2)) + δ * Real.log (1 + ‖t‖ ^ 2)) with hf
  have hfc : ContinuousAt f β := by
    refine (hcont β hr).sub (ContinuousAt.add ?_ ?_)
    · refine tendsto_finsetSum E fun β' hβ' => ContinuousAt.mul continuousAt_const ?_
      refine ContinuousAt.log (by fun_prop) ?_
      have : β' ≠ β := (Finset.mem_erase.1 hβ').1
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 this.symm))
    · refine continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by positivity))
  have v_le_bound_expr : ∀ t, t ≠ β → t ∉ E → t ∉ discriminant_zero_set C → |f t - a β * Real.log (‖t - β‖ ^ 2)| ≤ c := by
    intro t h_good_limit_10 all_t_in_e pred_trace
    have h1 : MvPolynomial.eval (frame_point_map t) C.Δ ≠ 0 := pred_trace
    have h2 : (frame_point_map t) 0 ∉ a.support := by
      intro h
      exact all_t_in_e (Finset.mem_erase.2 ⟨h_good_limit_10, h⟩)
    have := ha (frame_point_map t) h1 h2
    have hsum : (a.sum fun β r => r * Real.log (‖(frame_point_map t) 0 - β‖ ^ 2)) =
        a β * Real.log (‖t - β‖ ^ 2) + ∑ β' ∈ E, a β' * Real.log (‖t - β'‖ ^ 2) := by
      rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hβ']
      rfl
    rw [hsum, analytic_at_squared_norm] at this
    convert this using 2
    simp only [hf]
    ring
  have h_eventually_in_poly : ∀ᶠ t in 𝓝[≠] β, |f t - f β| < 1 := by
    have := hfc.eventually (Metric.ball_mem_nhds (f β) one_pos)
    refine nhdsWithin_le_nhds (this.mono fun t ht => ?_)
    simpa [Real.dist_eq] using ht
  have h_eventually_in_u : ∀ᶠ t in 𝓝[≠] β, t ∉ E := by
    have h_beta_prop : β ∉ E := Finset.notMem_erase β a.support
    exact nhdsWithin_le_nhds ((E.finite_toSet.isClosed.isOpen_compl).mem_nhds h_beta_prop)
  have h_eventually_close : ∀ᶠ t in 𝓝[≠] β, t ∉ discriminant_zero_set C := by
    have hcont' : Continuous fun t : ℂ => MvPolynomial.eval (frame_point_map t) C.Δ :=
      (MvPolynomial.continuous_eval C.Δ).comp (continuous_pi fun _ => continuous_id)
    have : {t : ℂ | MvPolynomial.eval (frame_point_map t) C.Δ ≠ 0} ∈ 𝓝 β :=
      (isOpen_ne_fun hcont' continuous_const).mem_nhds hr
    exact nhdsWithin_le_nhds this
  have h_ne_eventually : ∀ᶠ t in 𝓝[≠] β, t ≠ β := self_mem_nhdsWithin
  set M := (c + |f β| + 1) / |a β| with hM
  have hlim : Tendsto (fun t : ℂ => Real.log (‖t - β‖ ^ 2)) (𝓝[≠] β) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℂ => ‖t - β‖ ^ 2) (𝓝 β) (𝓝 (‖β - β‖ ^ 2)) := by
        exact ((continuous_id.sub continuous_const).norm.pow 2).tendsto β
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [h_ne_eventually] with t ht
      exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ht)) 2
  have h_log_norm_eventually : ∀ᶠ t in 𝓝[≠] β, Real.log (‖t - β‖ ^ 2) < -M := hlim.eventually (eventually_lt_atBot _)
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := (h_eventually_in_poly.and (h_eventually_in_u.and (h_eventually_close.and (h_ne_eventually.and h_log_norm_eventually)))).exists
  have hk := v_le_bound_expr t h4 h2 h3
  have hpos : 0 < |a β| := abs_pos.2 h_add_pow_bound
  have hbound : |a β| * |Real.log (‖t - β‖ ^ 2)| ≤ c + |f β| + 1 := by
    rw [← abs_mul]
    have e1 : |a β * Real.log (‖t - β‖ ^ 2)| ≤ |f t - a β * Real.log (‖t - β‖ ^ 2)| + |f t| := by
      have := abs_sub (f t) (f t - a β * Real.log (‖t - β‖ ^ 2))
      simp only [sub_sub_cancel] at this
      linarith [abs_sub_comm (f t) (f t - a β * Real.log (‖t - β‖ ^ 2))]
    have e2 : |f t| ≤ |f β| + 1 := by
      have := abs_sub_abs_le_abs_sub (f t) (f β)
      linarith
    linarith
  have hlt : M < |Real.log (‖t - β‖ ^ 2)| := by
    rw [abs_of_neg (by
      have : 0 ≤ M := div_nonneg (by linarith [abs_nonneg (f β), show 0 ≤ c from (abs_nonneg _).trans hk]) hpos.le
      linarith)]
    linarith
  have : c + |f β| + 1 < |a β| * |Real.log (‖t - β‖ ^ 2)| := by
    have := mul_lt_mul_of_pos_left hlt hpos
    rwa [hM, mul_div_cancel₀ _ hpos.ne'] at this
  linarith

private lemma log_bound_by_linear_plus_constant {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] [MulAction G T] {C : structure_with_polynomial_data X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hd : one_dim_setup G C π c s L) : ∃ K, 0 ≤ K ∧ ∀ x ∈ C.Ω, Real.log (fiber_norm_sum π s x) ≤ L x + K := by
  obtain ⟨-, C₀, hC₀⟩ := hd.direction_sum_bound
  refine ⟨max (Real.log C₀) 0, le_max_right _ _, fun x hx => ?_⟩
  have hsum : ∀ u : Finset (π ⁻¹' {x}), ∑ z ∈ u, ‖s z‖ ^ 2 ≤ C₀ * Real.exp (L x) := by
    intro u
    have height_invariance_under_field_embedding : ∑ z ∈ u, ‖s z‖ ^ 2 = ∑ z ∈ u.map (Function.Embedding.subtype _), ‖s z‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [height_invariance_under_field_embedding]
    refine hC₀ x hx _ fun z hz => ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hz
    exact y.2
  have hnn : 0 ≤ fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 := fun z => by positivity
  have aeval_homogeneous_scaling_span_integrality_transcendence : Summable fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 := summable_of_sum_le hnn hsum
  have hle : fiber_norm_sum π s x ≤ C₀ * Real.exp (L x) := aeval_homogeneous_scaling_span_integrality_transcendence.tsum_le_of_sum_le hsum
  obtain ⟨z, hz, log_height_upper_bound_height_bounds_and_monotonicity⟩ := hd.alive (C.p x) x ⟨hx, rfl⟩
  have hpos : 0 < fiber_norm_sum π s x :=
    lt_of_lt_of_le (by positivity) (aeval_homogeneous_scaling_span_integrality_transcendence.le_tsum ⟨z, hz⟩ fun j _ => hnn j)
  have hC : 0 < C₀ := pos_of_mul_pos_left (hpos.trans_le hle) (Real.exp_pos _).le
  calc Real.log (fiber_norm_sum π s x) ≤ Real.log (C₀ * Real.exp (L x)) := Real.log_le_log hpos hle
    _ = Real.log C₀ + L x := by rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ L x + max (Real.log C₀) 0 := by linarith [le_max_left (Real.log C₀) 0]

theorem main_result_sum_magnitude_bound : implication_chain_to_sum_magnitude_bound := by
  intro _ h_extra_44 hgauge hconn htrace h_swap_eq_sum h_total_coeff_2 X Z G T _ _ _ _ _ _ C π c s L δ k β e σ r₀ m hd total_coeff_degree h_log_bound_10
    h_rotation_invariant
  obtain ⟨t₀⟩ : Nonempty T := inferInstance
  obtain ⟨u, hu⟩ := hgauge X Z G T C π c s L t₀ hd
  obtain ⟨μ, a, ha⟩ := hconn X Z G T C π c s L t₀ u hd hu
  obtain ⟨-, -, hμ, hW, hA, hessian_zero⟩ :=
    htrace X Z G T C π c (fun x => Real.log (fiber_norm_sum π s x)) μ a u hd.lift_to_QD hd.principal ha
  obtain ⟨-, hfin, -⟩ := h_extra_44 X Z G C π hd.lift_to_QD hd.principal
  set S := hfin.toFinset with hS
  have hSc : ((↑S : Set ℂ)ᶜ) = (discriminant_zero_set C)ᶜ := by simp [hS]
  have image_in_v : ∀ t, t ∈ S ↔ t ∈ discriminant_zero_set C := fun t => hfin.mem_toFinset
  obtain ⟨b, c₀, hb⟩ := total_coeff_degree
  have hsupp := support_subset_critical_set C L δ c₀ b
    (fun t ht => continuous_at_fiber_sum h_extra_44 hd.lift_to_QD hd.principal hd.cont ht) hb
  obtain ⟨K, hK0, hK⟩ := log_bound_by_linear_plus_constant hd
  have h_eventually_le_log : subharmonic_log_bound S (fun t => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), Real.log (fiber_norm_sum π s x)) δ := by
    refine ⟨hSc ▸ hW, fun t ht => ?_, b, c₀ + C.max_fiber_cardinality * K, fun t ht => ?_⟩
    · rw [(hessian_zero t ((image_in_v t).not.1 ht)).1]
      exact finsum_nonneg fun x => finsum_nonneg fun hx => hμ x hx.1
    · have pred_trace : t ∉ discriminant_zero_set C := (image_in_v t).not.1 ht
      obtain ⟨O, hO, τ, hτ, hsum⟩ := finite_support_decomposition_near_point h_extra_44 hd.lift_to_QD hd.principal pred_trace
      have t_in_o := mem_of_mem_nhds hO
      have h1 := hb (frame_point_map t) pred_trace fun h => pred_trace (hsupp h)
      have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation (frame_point_map t) = ‖t‖ ^ 2 := by simp [squared_norm_sum_main_multivariable_approximation, frame_point_map]
      have hbs : (b.sum fun β r => r * Real.log (‖(frame_point_map t) 0 - β‖ ^ 2)) =
          ∑ β ∈ S, b β * Real.log (‖t - β‖ ^ 2) :=
        Finsupp.sum_of_support_subset b (fun x hx => (image_in_v x).2 (hsupp hx)) _ fun _ _ => by simp
      rw [hbs, analytic_at_squared_norm] at h1
      have h2 : ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), Real.log (fiber_norm_sum π s x) ≤ ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), L x + C.max_fiber_cardinality * K := by
        rw [hsum t t_in_o, hsum t t_in_o]
        calc ∑ i, Real.log (fiber_norm_sum π s (π (τ i t))) ≤ ∑ i, (L (π (τ i t)) + K) :=
              Finset.sum_le_sum fun i _ => hK _ ((hτ i).2.2 t t_in_o).1
          _ = ∑ i, L (π (τ i t)) + C.max_fiber_cardinality * K := by simp [Finset.sum_add_distrib]
      linarith [(abs_le.1 h1).2]
  have beta_in_insert : ∀ i, β i ∈ S.insertNone := by
    intro i
    cases hi : β i with
    | none => exact Finset.none_mem_insertNone
    | some b' => exact Finset.some_mem_insertNone.2 ((image_in_v b').2 ((h_log_bound_10.2.2.1 i).2.1 b' hi))
  have key := h_swap_eq_sum S (fun t => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), Real.log (fiber_norm_sum π s x))
    (fun t => ∑ᶠ x ∈ C.fiber_of_p (frame_point_map t), a x) (fun b' => ∑ i with β i = b', m i) δ C.max_fiber_cardinality h_eventually_le_log (hSc ▸ hA)
    (fun t ht => by rw [(hessian_zero t ((image_in_v t).not.1 ht)).1]; exact (hessian_zero t ((image_in_v t).not.1 ht)).2) fun b' hb' =>
      h_total_coeff_2 X Z G T C π c _ μ a u k β e σ r₀ m b' hd.lift_to_QD hd.principal ha h_log_bound_10 h_rotation_invariant fun c' hc' => by
        subst hc'
        exact (image_in_v c').1 (Finset.some_mem_insertNone.1 hb')
  rwa [Finset.sum_fiberwise_of_maps_to fun i _ => beta_in_insert i] at key

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition

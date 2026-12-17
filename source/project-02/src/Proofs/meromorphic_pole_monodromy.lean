import Proofs.box_twist_implication_chain

noncomputable section

open Set Filter Topology Metric

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

private theorem section_uniqueness {Y : Type} {σ σ' : ℂ → Y} {φ : Y → ℝ} {a b : ℝ}
    (he : σ =ᶠ[𝓝[≠] (0 : ℂ)] σ') (ha : log_growth_condition_height_bound_conjectures_3 σ φ a) (hb : log_growth_condition_height_bound_conjectures_3 σ' φ b) : a = b := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨c', hc'⟩ := hb
  by_contra hab
  have hsq : Tendsto (fun s : ℂ => ‖s‖ ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℂ => ‖s‖ ^ 2) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ 2)) :=
        (continuous_norm.pow 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hs)
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have nonvanishing_log_representation := (Real.tendsto_log_nhdsNE_zero.comp hsq).eventually
    (eventually_le_atBot (-(|c| + |c'| + 1) / |a - b|))
  obtain ⟨s, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation_2, h_matroid_closure⟩ := (hc.and (hc'.and (he.and nonvanishing_log_representation))).exists
  set L := Real.log (‖s‖ ^ 2)
  have hL : L ≤ -(|c| + |c'| + 1) / |a - b| := h_matroid_closure
  have hab' : |(a - b) * L| ≤ |c| + |c'| := by
    rw [h_unit_valuation_2] at hs1
    calc |(a - b) * L| = |(φ (σ' s) - b * L) - (φ (σ' s) - a * L)| := by ring_nf
      _ ≤ |φ (σ' s) - b * L| + |φ (σ' s) - a * L| := abs_sub _ _
      _ ≤ |c| + |c'| := by linarith [le_abs_self c, le_abs_self c']
  have h_l_neg : L < 0 := hL.trans_lt (div_neg_of_neg_of_pos (by linarith [abs_nonneg c, abs_nonneg c']) hpos)
  rw [abs_mul, abs_of_neg h_l_neg] at hab'
  have : |c| + |c'| + 1 ≤ |a - b| * -L := by
    rw [le_div_iff₀ hpos] at hL
    linarith
  linarith

private theorem pole_order_invariant_under_agreement {X : Type} [TopologicalSpace X] (A : dynamical_system_data X) {σ σ' : ℂ → X}
    {P : A.G → Prop} (he : σ =ᶠ[𝓝[≠] (0 : ℂ)] σ') (h : A.subadditive_monotone_function_weight_system_pairing_2 σ P) : A.subadditive_monotone_function_weight_system_pairing_2 σ' P := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 he
  filter_upwards [h, Ioo_mem_nhdsGT hε] with r hr hrε γ hγ hπ g hg
  refine hr γ hγ (fun θ hθ => (hπ θ hθ).trans (hball ⟨?_, ?_⟩).symm) g hg
  · simp [norm_circleMap_zero, abs_of_pos hrε.1, hrε.2]
  · exact circleMap_ne_center hrε.1.ne'

private theorem existence_closed_loop_near_pole (error_term_basic_properties : dual_subfield_closure) {X : Type} [TopologicalSpace X] (A : dynamical_system_data X)
    (j : ℕ) (σ : ℂ → A.finite_intermediate_fields j) (hσ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) ∧
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = (A.proj j ∘ σ) (circleMap 0 r θ)) ∧
      ∃ g ∈ A.N j, γ (2 * Real.pi) = g • γ 0 := by
  have main_conjunction_third_group_holds : IsCoveringMap (Quotient.mk'' : A.Z → A.finite_intermediate_fields j) :=
    isCoveringMap_iff_isCoveringMapOn_univ.2 (error_term_basic_properties X A j).2.2.2.1.covering
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hσ
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hpos : 0 < 2 * Real.pi := by positivity
  have hcont : Continuous fun t : unitInterval => σ (circleMap 0 r (2 * Real.pi * t)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have : ContinuousAt σ (circleMap 0 r (2 * Real.pi * t)) :=
      hball ⟨by simp [norm_circleMap_zero, abs_of_pos hr.1, hr.2], circleMap_ne_center hr.1.ne'⟩
    exact ContinuousAt.comp (f := fun t : unitInterval => circleMap 0 r (2 * Real.pi * t)) this
      ((continuous_circleMap 0 r).comp (continuous_const.mul continuous_subtype_val)).continuousAt
  let c : C(unitInterval, A.finite_intermediate_fields j) := ⟨_, hcont⟩
  obtain ⟨Γ, hΓ, -⟩ := main_conjunction_third_group_holds.exists_path_lifts c (c 0).out (Quotient.out_eq _).symm
  have h_continuous_map : ∀ t, (Quotient.mk'' (Γ t) : A.finite_intermediate_fields j) = σ (circleMap 0 r (2 * Real.pi * t)) :=
    fun t => congrFun hΓ t
  refine ⟨fun θ => Γ (projIcc 0 1 zero_le_one (θ / (2 * Real.pi))), ?_, ?_, ?_⟩
  · exact (Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const _))).continuousOn
  · intro θ hθ
    have h_theta_2 : θ / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hθ.1 hpos.le, (div_le_one hpos).2 hθ.2⟩
    show A.proj j (Quotient.mk'' (Γ _)) = _
    rw [h_continuous_map, projIcc_of_mem _ h_theta_2]
    simp [mul_div_cancel₀ _ hpos.ne']
  · have e : (Quotient.mk'' (Γ 1) : A.finite_intermediate_fields j) = Quotient.mk'' (Γ 0) := by
      rw [h_continuous_map, h_continuous_map]
      simpa using congrArg σ (periodic_circleMap 0 r 0)
    obtain ⟨g, hg⟩ := Quotient.exact e
    refine ⟨g, g.2, ?_⟩
    simp only [div_self hpos.ne', zero_div, projIcc_left, projIcc_right]
    exact hg.symm

theorem five_hypothesis_implication_g : implication_covering_tower_to_divisor_property := by
  intro error_term_basic_properties h_monodromy_lift monodromy_lifts multidisk_to_conjugacy n N X _ U A T θ a hU hcov hθ det_bound_divisibility
  obtain ⟨h, infimum_related_value, kernel_nonzero, h_intro_b⟩ := monodromy_lifts n N X U T hU hcov
  have hloc : ∀ γ (h_q : lifting_data_valuation_ring_axioms n), ∃ ρ > (0 : ℝ), ∃ mm : (Fin n → ℕ) → A.G,
      h_q ∈ ball (T γ).c (2 * (T γ).r) → ∀ ζ, admissible_analytic_path (T γ) ζ → ζ 0 ∈ ball h_q ρ →
        A.subadditive_monotone_function_weight_system_pairing_2 ((T γ).ι ∘ ζ) (IsConj (mm fun i => a γ i * analyticOrderNatAt (fun s => ζ s i) 0)) := by
    intro γ h_q
    by_cases hz : h_q ∈ ball (T γ).c (2 * (T γ).r)
    · obtain ⟨ρ, hρ, mm, hmm⟩ := multidisk_to_conjugacy n X U A (T γ) θ (a γ) hU (hcov.1 γ) (hθ γ) det_bound_divisibility h_q hz
      exact ⟨ρ, hρ, mm, fun _ => hmm⟩
    · exact ⟨1, one_pos, fun _ => 1, fun h => absurd h hz⟩
  choose ρ hρ mm hmm using hloc
  have hsub : ∀ γ, ∃ t : Finset (lifting_data_valuation_ring_axioms n), (∀ x ∈ t, x ∈ closedBall (T γ).c (T γ).r) ∧
      closedBall (T γ).c (T γ).r ⊆ ⋃ x ∈ t, ball x (ρ γ x) := fun γ =>
    (isCompact_closedBall _ _).elim_nhds_subcover _ fun x _ => ball_mem_nhds x (hρ γ x)
  choose t ht h_choose_4 using hsub
  refine ⟨h, infimum_related_value, kernel_nonzero, fun m => ?_⟩
  let F : Set A.G := {g | g ≠ 1 ∧ ∃ γ, ∃ h_q ∈ t γ, ∃ v : Fin n → Fin ⌈m⌉₊, g = mm γ h_q fun i => v i}
  have hF : F.Finite := (Set.finite_range fun p : (γ : Fin N) × (t γ) × (Fin n → Fin ⌈m⌉₊) =>
      mm p.1 p.2.1 fun i => p.2.2 i).subset (by
    rintro g ⟨-, γ, h_q, h_46, v, rfl⟩
    exact ⟨⟨γ, ⟨h_q, h_46⟩, v⟩, rfl⟩)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ j in atTop, ∀ g ∈ F, g ∉ A.N j :=
    (eventually_all_finite hF).2 fun g hg => A.residual.2 g hg.1
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with j hj
  intro σ b hσ hh hb
  by_contra hcon
  obtain ⟨corollary_Q, main_result_assembled_ultrametric_germ_davenport⟩ := not_or.1 hcon
  replace main_result_assembled_ultrametric_germ_davenport := lt_of_not_ge main_result_assembled_ultrametric_germ_davenport
  have hpr : IsCoveringMap (A.proj j) := (error_term_basic_properties X A j).2.2.1
  have hτ : U.power_series_interpolation_condition (A.proj j ∘ σ) :=
    ⟨hσ.1.mono fun s hs => ⟨hpr.continuous.continuousAt.comp hs.1, hs.2⟩, hσ.2⟩
  obtain ⟨γ, ζ, hζ, zeta_nonneg, h_proj_bound⟩ := h_intro_b (A.proj j ∘ σ) hτ hh
  obtain ⟨-, add_order_eq_n⟩ := h_monodromy_lift n X U (T γ) θ (a γ) ζ hU (hcov.1 γ) (hθ γ) hζ
  have hbv := section_uniqueness h_proj_bound hb add_order_eq_n
  obtain ⟨h_q, h_mem_iunion, h_46⟩ : ∃ h_q ∈ t γ, ζ 0 ∈ ball h_q (ρ γ h_q) := by
    simpa using h_choose_4 γ zeta_nonneg
  have opaque_X_property_from_group_data : h_q ∈ ball (T γ).c (2 * (T γ).r) :=
    closedBall_subset_ball (by linarith [(hcov.1 γ).2.1]) (ht γ h_q h_mem_iunion)
  have h1 := pole_order_invariant_under_agreement A h_proj_bound.symm (hmm γ h_q opaque_X_property_from_group_data ζ hζ h_46)
  have h2 := det_bound_divisibility _ b hτ hb
  have h3 := existence_closed_loop_near_pole error_term_basic_properties A j σ (hσ.1.mono fun s hs => hs.1)
  obtain ⟨r, hr1, norm_inv_two_real_le_one, lift, hlc, l_pi_bounds, g, h_g_le_n, hg⟩ := (h1.and (h2.and h3)).exists
  have c1 := hr1 lift hlc l_pi_bounds g hg
  have hg1 : g ≠ 1 := fun e => corollary_Q ((norm_inv_two_real_le_one lift hlc l_pi_bounds g hg).1 e)
  have norm_bound_4 : ∀ i, a γ i * analyticOrderNatAt (fun s => ζ s i) 0 < ⌈m⌉₊ := by
    intro i
    have hle : ((a γ i * analyticOrderNatAt (fun s => ζ s i) 0 : ℕ) : ℝ) ≤
        ((∑ k, a γ k * analyticOrderNatAt (fun s => ζ s k) 0 : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun k => a γ k * analyticOrderNatAt (fun s => ζ s k) 0)
        (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast (hle.trans_lt (by linarith)).trans_le (Nat.le_ceil m)
  have isderm_implies_homogeneity : mm γ h_q (fun i => a γ i * analyticOrderNatAt (fun s => ζ s i) 0) ∈ F :=
    ⟨fun e => hg1 (isConj_one_right.1 (e ▸ c1)), γ, h_q, h_mem_iunion, fun i => ⟨_, norm_bound_4 i⟩, rfl⟩
  refine hj _ isderm_implies_homogeneity ?_
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_comm.1 c1)
  rw [← hc]
  exact (A.residual.1 j).1.conj_mem g h_g_le_n c

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition

import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.local_root_continuity_and_separation
open _root_.bounded_height_framework.height_bound_conjectures_2.Order group_cocycle_and_valuation_axioms Complex

variable {k d : ℕ}

private theorem local_root_continuity (gram_fibre_conditions : gram_and_fibre_conditions) (hk : 0 < k) (u₀ : integral_data k d)
    (z : ℂ × ℂ) (hsep : (u₀.F z.1).Separable) (bounded_integral_power_and_root : (u₀.F z.1).IsRoot z.2) :
    ∃ (g : ℂ → ℂ) (V : Set ℂ), IsOpen V ∧ z.1 ∈ V ∧ ContinuousOn g V ∧ g z.1 = z.2 ∧
      ∀ T ∈ V, (u₀.F T).IsRoot (g T) := by
  obtain ⟨hcov, -⟩ := gram_fibre_conditions k d hk
  let p : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨((u₀, z.1), z.2), bounded_integral_power_and_root⟩
  obtain ⟨e, hpe, hfe⟩ := hcov.isLocalHomeomorphOn p (by exact hsep)
  have hep : e p = (u₀, z.1) := (congrFun hfe p).symm
  have h_vf_bound : ∀ q ∈ e.target, (e.symm q).1.1 = q := fun q hq =>
    (congrFun hfe (e.symm q)).trans (e.right_inv hq)
  have main_conjunction_third_group_holds : Continuous fun T : ℂ => (u₀, T) := continuous_const.prodMk continuous_id
  refine ⟨fun T => (e.symm (u₀, T)).1.2, (fun T => (u₀, T)) ⁻¹' e.target,
    e.open_target.preimage main_conjunction_third_group_holds, ?_, ?_, ?_, ?_⟩
  · show (u₀, z.1) ∈ e.target
    rw [← hep]
    exact e.map_source hpe
  · exact (continuous_snd.comp continuous_subtype_val).comp_continuousOn
      (e.continuousOn_symm.comp main_conjunction_third_group_holds.continuousOn fun T hT => hT)
  · show (e.symm (u₀, z.1)).1.2 = z.2
    rw [← hep, e.left_inv hpe]
  · intro T hT
    have complex_sign_to_zmod2 := (e.symm (u₀, T)).2
    rw [h_vf_bound _ hT] at complex_sign_to_zmod2
    exact complex_sign_to_zmod2

theorem connected_component_separation_bound (gram_fibre_conditions : gram_and_fibre_conditions) (implies_winding_connectivity : frame_winding_number_local_connectivity)
    (S : Frame k d) (u₀ : integral_data k d) (A A' : ℝ) (B : ℂ) (b₀ : ℂ × ℂ → Fin k → ℂ) (hk : 0 < k)
    (hB : B.re ∈ Ioo A A') (hreg : ∀ T : ℂ, T.re ∈ Icc A A' → T ≠ B → (u₀.F T).Separable)
    (hb₀ : ∀ z ∈ u₀.def_X univ, ContinuousAt b₀ z) (h' : ℝ) (hh' : B.im < h') (c ρ : ℝ) (hρ : 0 < ρ)
    (hsep : ∀ x y : ℝ, x ∈ Ioo A A' → x ≠ B.re → (⟨x, y⟩ : ℂ) ∈ ball B ρ → ∀ j j',
      ¬(S.M u₀ A A' h').SameCycle j j' →
        c ≤ ‖b₀ (⟨x, y⟩, S.Y j' (u₀, x, y)) - b₀ (⟨x, y⟩, S.Y j (u₀, x, y))‖) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ u₀.def_X (ball B r \ {B}), ∀ z' ∈ u₀.def_X (ball B r \ {B}),
      z'.1 = z.1 → z' ∉ connectedComponentIn (u₀.def_X (ball B r \ {B})) z → c ≤ ‖b₀ z' - b₀ z‖ := by
  obtain ⟨N, hN⟩ := eventually_atBot.1 (S.low u₀)
  set h := min N (B.im - 1) with h_witt_eq
  have card_bound_11 : h < B.im := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h_valuation_geometric_conditions : ∀ x ∈ Icc A A', x ≠ B.re → ∀ y, is_wth_power_form u₀ x y := fun x hx hxB y =>
    hreg ⟨x, y⟩ hx fun hxy => hxB (by rw [← hxy])
  have hA : A ∈ Icc A A' := ⟨le_rfl, hB.1.le.trans hB.2.le⟩
  have hA' : A' ∈ Icc A A' := ⟨hB.1.le.trans hB.2.le, le_rfl⟩
  have hadm : ext_is_good u₀ A A' h := ⟨hA.2, fun y => ⟨h_valuation_geometric_conditions A hA hB.1.ne y, h_valuation_geometric_conditions A' hA' hB.2.ne' y⟩,
    fun x hx => hreg ⟨x, h⟩ hx fun hxB => by
      have := congrArg Complex.im hxB
      simp only at this
      linarith⟩
  have hM : S.M u₀ A A' h = 1 := hN h (min_le_left _ _) A A' hadm
  obtain ⟨-, house_one_le_one_house_function_and_theta_polynomials⟩ := implies_winding_connectivity k d S u₀ A A' h h' B hk hB ⟨card_bound_11, hh'⟩ fun x hx y hxy =>
    hreg ⟨x, y⟩ hx fun hxB => by
      subst hxB
      rcases hxy with hxy | hxy
      · exact hxy rfl
      · exact hxy.2 rfl
  have hr₀ : 0 < min ρ (min (B.re - A) (A' - B.re)) :=
    lt_min hρ (lt_min (by linarith [hB.1]) (by linarith [hB.2]))
  filter_upwards [house_one_le_one_house_function_and_theta_polynomials, Ioo_mem_nhdsGT hr₀] with r hr hrs
  have h_exp_ineq : r ≤ ρ := hrs.2.le.trans (min_le_left _ _)
  have hball : ∀ T ∈ ball B r, T.re ∈ Ioo A A' := by
    intro T hT
    have hle : |T.re - B.re| < r := by
      have := Complex.abs_re_le_norm (T - B)
      rw [mem_ball, dist_eq_norm] at hT
      simp only [Complex.sub_re] at this
      linarith
    have h1 : r ≤ B.re - A := hrs.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : r ≤ A' - B.re := hrs.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_lt] at hle
    constructor <;> linarith
  have key : ∀ (x y : ℝ) (Y Y' : ℂ), x ≠ B.re → ((⟨x, y⟩ : ℂ), Y) ∈ u₀.def_X (ball B r \ {B}) →
      ((⟨x, y⟩ : ℂ), Y') ∈ u₀.def_X (ball B r \ {B}) →
      ((⟨x, y⟩ : ℂ), Y') ∉ connectedComponentIn (u₀.def_X (ball B r \ {B})) ((⟨x, y⟩ : ℂ), Y) →
      c ≤ ‖b₀ ((⟨x, y⟩ : ℂ), Y') - b₀ ((⟨x, y⟩ : ℂ), Y)‖ := by
    intro x y Y Y' hx hY hY' hnot
    have hxs : x ∈ Ioo A A' := hball _ hY.1.1
    obtain ⟨hbij, -, -⟩ := S.line u₀ x y (h_valuation_geometric_conditions x (Ioo_subset_Icc_self hxs) hx)
    have hroots : ∀ Z, ((⟨x, y⟩ : ℂ), Z) ∈ u₀.def_X (ball B r \ {B}) →
        Z ∈ (u₀.F ⟨x, y⟩).rootSet ℂ := fun Z morphism_evaluation_at_points =>
      (Polynomial.mem_rootSet_of_ne morphism_evaluation_at_points.2.1.ne_zero).2 (by simpa using morphism_evaluation_at_points.2.2)
    obtain ⟨j, -, hj⟩ := hbij.surjOn (hroots Y hY)
    obtain ⟨j', -, hj'⟩ := hbij.surjOn (hroots Y' hY')
    subst hj hj'
    by_cases hc : (S.M u₀ A A' h').SameCycle j j'
    · refine absurd (hr x y j j' hY.1.1 hx ?_) hnot
      rw [hM, inv_one, one_mul, mul_one, ite_self]
      exact hc
    · exact hsep x y hxs hx (ball_subset_ball h_exp_ineq hY.1.1) j j' hc
  rintro ⟨⟨x, y⟩, Y⟩ hz ⟨T', Y'⟩ hz' heq hnot
  simp only at heq
  subst heq
  by_cases hasFDeriv_re_of_hasDerivAt : x ≠ B.re
  · exact key x y Y Y' hasFDeriv_re_of_hasDerivAt hz hz' hnot
  rw [not_ne_iff] at hasFDeriv_re_of_hasDerivAt
  set T : ℂ := ⟨x, y⟩ with hT
  obtain ⟨g, V, hVo, h_quad_relation, alg_elem_in_bot_over_alg_closed, h_cutoff_estimate, hgr⟩ :=
    local_root_continuity gram_fibre_conditions hk u₀ (T, Y) hz.2.1 hz.2.2
  obtain ⟨g', V', g_exists_2, omega_subset, h_local_data, h_extra_37, h_degree_eq_7⟩ :=
    local_root_continuity gram_fibre_conditions hk u₀ (T, Y') hz'.2.1 hz'.2.2
  have hUo : IsOpen (ball B r \ {B}) := isOpen_ball.sdiff isClosed_singleton
  obtain ⟨ε₀, hε₀, hsub⟩ := Metric.isOpen_iff.1 ((hVo.inter g_exists_2).inter hUo) T ⟨⟨h_quad_relation, omega_subset⟩, hz.1⟩
  have h_extra_hypothesis : ∀ (f : ℂ → ℂ) (W : Set ℂ) (Z : ℂ), ball T ε₀ ⊆ W → ContinuousOn f W → f T = Z →
      (∀ S ∈ W, (u₀.F S).IsRoot (f S)) → ∀ S ∈ ball T ε₀,
        (S, f S) ∈ connectedComponentIn (u₀.def_X (ball B r \ {B})) (T, Z) := by
    intro f W Z hW hf h_exists_24 hfr S hS
    have hpre : IsPreconnected ((fun S => (S, f S)) '' ball T ε₀) :=
      (convex_ball T ε₀).isPreconnected.image _ ((continuousOn_id.prodMk hf).mono hW)
    refine hpre.subset_connectedComponentIn ⟨T, mem_ball_self hε₀, by simp [h_exists_24]⟩ ?_ ⟨S, hS, rfl⟩
    rintro _ ⟨S', hS', rfl⟩
    have hSU := (hsub hS').2
    exact ⟨hSU, hreg S' (Ioo_subset_Icc_self (hball S' hSU.1)) hSU.2, hfr S' (hW hS')⟩
  have hbound : ∀ ε ∈ Ioo (0 : ℝ) ε₀, c ≤ ‖b₀ (T + ε, g' (T + ε)) - b₀ (T + ε, g (T + ε))‖ := by
    intro ε hε
    have hmem : T + (ε : ℂ) ∈ ball T ε₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε.1]
      exact hε.2
    have h1 := h_extra_hypothesis g V Y (fun S hS => (hsub hS).1.1) alg_elem_in_bot_over_alg_closed h_cutoff_estimate hgr _ hmem
    have h2 := h_extra_hypothesis g' V' Y' (fun S hS => (hsub hS).1.2) h_local_data h_extra_37 h_degree_eq_7 _ hmem
    have h_one_le_t_pow : T + (ε : ℂ) = ⟨x + ε, y⟩ := by apply Complex.ext <;> simp [hT]
    rw [h_one_le_t_pow] at h1 h2 ⊢
    refine key (x + ε) y _ _ (by rw [hasFDeriv_re_of_hasDerivAt]; linarith [hε.1]) (connectedComponentIn_subset _ _ h1)
      (connectedComponentIn_subset _ _ h2) fun opaque_X_property_from_group_data => hnot ?_
    rw [connectedComponentIn_eq h1, connectedComponentIn_eq opaque_X_property_from_group_data, ← connectedComponentIn_eq h2]
    exact mem_connectedComponentIn hz'
  have h_linear_map_2 : Tendsto (fun ε : ℝ => T + (ε : ℂ)) (𝓝 0) (𝓝 T) := by
    have : Continuous fun ε : ℝ => T + (ε : ℂ) := continuous_const.add Complex.continuous_ofReal
    simpa using this.tendsto 0
  have existence_special_eigenvector : ∀ (f : ℂ → ℂ) (W : Set ℂ) (Z : ℂ), IsOpen W → T ∈ W → ContinuousOn f W → f T = Z →
      (T, Z) ∈ u₀.def_X univ → Tendsto (fun ε : ℝ => b₀ (T + ε, f (T + ε))) (𝓝 0) (𝓝 (b₀ (T, Z))) := by
    intro f W Z hW h_kernel_bound_3 hf h_exists_24 morphism_evaluation_at_points
    subst h_exists_24
    have bilinear_form_add_left_pointwise_product_bilinear_shift : ContinuousAt (fun S => (S, f S)) T :=
      continuousAt_id.prodMk (hf.continuousAt (hW.mem_nhds h_kernel_bound_3))
    have := (hb₀ _ morphism_evaluation_at_points).tendsto.comp (bilinear_form_add_left_pointwise_product_bilinear_shift.tendsto.comp h_linear_map_2)
    simpa [Function.comp_def] using this
  have htend : Tendsto (fun ε : ℝ => ‖b₀ (T + ε, g' (T + ε)) - b₀ (T + ε, g (T + ε))‖) (𝓝[>] 0)
      (𝓝 ‖b₀ (T, Y') - b₀ (T, Y)‖) :=
    (((existence_special_eigenvector g' V' Y' g_exists_2 omega_subset h_local_data h_extra_37 ⟨trivial, hz'.2⟩).sub
      (existence_special_eigenvector g V Y hVo h_quad_relation alg_elem_in_bot_over_alg_closed h_cutoff_estimate ⟨trivial, hz.2⟩)).norm).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hbound ε hε)

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.local_root_continuity_and_separation

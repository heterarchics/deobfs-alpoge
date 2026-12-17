import Proofs.composite_algebraic_frame

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent
open root_continuation_monodromy

variable {k d : ℕ}

private lemma root_continuous_selection (hP : gram_and_fibre_conditions) (hk : 0 < k) (u : integral_data k d) (T y : ℂ)
    (hs : (u.F T).Separable) (hr : (u.F T).IsRoot y) :
    ∃ (σ : integral_data k d × ℂ → ℂ) (N : Set (integral_data k d × ℂ)) (ε : ℝ), 0 < ε ∧ IsOpen N ∧ (u, T) ∈ N ∧
      ContinuousOn σ N ∧ σ (u, T) = y ∧ ∀ p ∈ N, (p.1.F p.2).Separable ∧ (p.1.F p.2).IsRoot (σ p) ∧
        ‖σ p - y‖ < ε / 2 ∧ ∀ y', (p.1.F p.2).IsRoot y' → ‖y' - y‖ < ε → y' = σ p := by
  obtain ⟨hcov, h_cov_2, -⟩ := hP k d hk
  let E := {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2}
  let e₀ : E := ⟨((u, T), y), hr⟩
  obtain ⟨e, he₀, hfe⟩ := hcov.isLocalHomeomorphOn e₀ hs
  obtain ⟨t, ht, hte⟩ := isOpen_induced_iff.1 e.open_source
  have ht₀ : ((u, T), y) ∈ t := by
    have : e₀ ∈ Subtype.val ⁻¹' t := hte ▸ he₀
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ht _ ht₀
  have h_vf_bound : ∀ q ∈ e.source, (e q) = q.1.1 := fun q _ => by rw [← hfe]
  have hsymm : ∀ p ∈ e.target, (e.symm p).1.1 = p := fun p hp => by
    rw [← h_vf_bound _ (e.map_target hp), e.right_inv hp]
  set σ : integral_data k d × ℂ → ℂ := fun p => (e.symm p).1.2 with sigma_def
  have h_derivation_in : ContinuousOn σ e.target :=
    (by fun_prop : Continuous fun q : E => q.1.2).comp_continuousOn e.continuousOn_symm
  have hT : (u, T) ∈ e.target := by
    have := e.map_source he₀
    rwa [h_vf_bound _ he₀] at this
  have threshold_3 : σ (u, T) = y := by
    have : e.symm (e e₀) = e₀ := e.left_inv he₀
    rw [h_vf_bound _ he₀] at this
    show (e.symm (u, T)).1.2 = y
    rw [this]
  set N₀ := e.target ∩ ball (u, T) ε ∩ {w | (w.1.F w.2).Separable}
  have hN₀ : IsOpen N₀ := (e.open_target.inter isOpen_ball).inter h_cov_2
  refine ⟨σ, N₀ ∩ σ ⁻¹' ball y (ε / 2), ε, hε, (h_derivation_in.mono (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage hN₀ isOpen_ball,
    ⟨⟨⟨hT, mem_ball_self hε⟩, hs⟩, by simp [threshold_3, hε]⟩,
    h_derivation_in.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_left)), threshold_3,
    fun p hp => ?_⟩
  obtain ⟨⟨⟨existence_special_eigenvector, hpb⟩, hps⟩, h_sigma_cond_2⟩ := hp
  have bounded_integral_power_and_root : (p.1.F p.2).IsRoot (σ p) := by
    have := (e.symm p).2
    rwa [hsymm p existence_special_eigenvector] at this
  refine ⟨?_, bounded_integral_power_and_root, by simpa [dist_eq_norm] using h_sigma_cond_2, fun y' hy' hdy => ?_⟩
  · exact hps
  · let q : E := ⟨(p, y'), hy'⟩
    have hq : q ∈ e.source := by
      have : q.1 ∈ t := hball (by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hpb, by simpa [dist_eq_norm] using hdy⟩)
      rw [← hte]; exact this
    have h1 : e.symm (e q) = q := e.left_inv hq
    rw [h_vf_bound _ hq] at h1
    change e.symm p = q at h1
    show y' = (e.symm p).1.2
    rw [h1]

private lemma eventually_near_x (hP : gram_and_fibre_conditions) (hk : 0 < k) (u : integral_data k d) (x : ℝ) :
    ∀ᶠ b in 𝓝[≠] x, ∀ t, is_wth_power_form u b t := by
  have hfin : {T | ¬(u.F T).Separable}.Finite := ((hP k d hk).2.2 u).2.1
  have hB : (Complex.re '' {T | ¬(u.F T).Separable} \ {x})ᶜ ∈ 𝓝 x :=
    ((hfin.image _).sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hB, self_mem_nhdsWithin] with b hb hbx t
  by_contra ht_result
  exact hb ⟨⟨⟨b, t⟩, ht_result, rfl⟩, hbx⟩

private lemma frame_Y_is_root_root_continuity_and_factorization (S : Frame k d) {u : integral_data k d} {a : ℝ} (h : ℝ) (ha : ∀ t, is_wth_power_form u a t) (j : Fin k) :
    (u.F ⟨a, h⟩).IsRoot (S.Y j (u, a, h)) := by
  have hm := (S.line u a h ha).1.mapsTo (mem_univ j)
  rw [mem_rootSet] at hm
  simpa [IsRoot, coe_aeval_eq_eval] using hm.2

private lemma frame_Y_exhausts_roots (S : Frame k d) {u : integral_data k d} {a h : ℝ} {y : ℂ} (ha : ∀ t, is_wth_power_form u a t)
    (hy : (u.F ⟨a, h⟩).IsRoot y) : ∃ j, S.Y j (u, a, h) = y := by
  have hm : y ∈ (u.F ⟨a, h⟩).rootSet ℂ :=
    mem_rootSet.2 ⟨(ha h).ne_zero, by simpa [coe_aeval_eq_eval] using hy⟩
  obtain ⟨j, -, hj⟩ := (S.line u a h ha).1.surjOn hm
  exact ⟨j, hj⟩

private lemma continuous_real_to_complex_embedding : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := by
  have : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;> simp
  rw [this]; fun_prop

theorem cond_a_implies_d_result : composite_algebraic_properties_imply_unique_limit_local_constancy := by
  intro C k d S u hk z hz
  obtain ⟨-, hsep, bounded_integral_power_and_root⟩ := hz
  obtain ⟨σ, N, ε, hε, is_open_n, hN, h_derivation_in, h_sigma_cond, h_intro_48⟩ := root_continuous_selection C.gram_fibre_conditions hk u z.1 z.2 hsep bounded_integral_power_and_root
  set x₀ := z.1.re with hx₀
  set h := z.1.im with hh
  set L : ℝ → integral_data k d × ℂ := fun x => (u, ⟨x, h⟩) with hessian_def
  have hLc : Continuous L := continuous_const.prodMk (continuous_real_to_complex_embedding.comp (continuous_id.prodMk continuous_const))
  have l_nonneg : L x₀ = (u, z.1) := by simp [hessian_def, hx₀, hh]
  obtain ⟨ρ, hρ, h_rho_le_wide_d⟩ := Metric.eventually_nhds_iff.1 (hLc.tendsto x₀ (l_nonneg ▸ is_open_n.mem_nhds hN))
  have hright : ∀ᶠ b in 𝓝[>] x₀, ∀ t, is_wth_power_form u b t :=
    (eventually_near_x C.gram_fibre_conditions hk u x₀).filter_mono (nhdsWithin_mono _ fun b hb => ne_of_gt hb)
  obtain ⟨c, hc, h_is_integral_19⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hright
  set c' := min c (x₀ + ρ / 2) with hc'
  have h_x_lt_c : x₀ < c' := lt_min hc (by linarith)
  have hI : ∀ b ∈ Ioo x₀ c', (∀ t, is_wth_power_form u b t) ∧ L b ∈ N := fun b hb =>
    ⟨h_is_integral_19 ⟨hb.1, hb.2.trans_le (min_le_left _ _)⟩, h_rho_le_wide_d (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hb.1, hb.2, min_le_right c (x₀ + ρ / 2)])⟩
  have y_matches_sigma : ∀ b ∈ Ioo x₀ c', ∃ j, S.Y j (u, b, h) = σ (L b) := fun b hb =>
    frame_Y_exhausts_roots S (hI b hb).1 (h_intro_48 _ (hI b hb).2).2.1
  classical
  let J : ℝ → Fin k := fun b => if hb : ∃ j, S.Y j (u, b, h) = σ (L b) then hb.choose else ⟨0, hk⟩
  have left_kernel_of_one_minus_eps : ∀ b ∈ Ioo x₀ c', S.Y (J b) (u, b, h) = σ (L b) := fun b hb => by
    simp only [J, dite_eq_left (y_matches_sigma b hb)]; exact (y_matches_sigma b hb).choose_spec
  have ideal_sheaf_data_3 : ∀ b₀ ∈ Ioo x₀ c', ∀ᶠ b in 𝓝 b₀, J b = J b₀ := fun b₀ hb₀ => by
    have hY : ContinuousAt (fun b : ℝ => S.Y (J b₀) (u, b, h)) b₀ :=
      ((S.line u b₀ h (hI b₀ hb₀).1).2.1 (J b₀)).comp (f := fun b : ℝ => (u, b, h)) (by fun_prop)
    have complex_sign_to_zmod2 : S.Y (J b₀) (u, b₀, h) ∈ ball z.2 ε := by
      rw [mem_ball, dist_eq_norm, left_kernel_of_one_minus_eps b₀ hb₀]; linarith [(h_intro_48 _ (hI b₀ hb₀).2).2.2.1]
    filter_upwards [hY.eventually (isOpen_ball.mem_nhds complex_sign_to_zmod2), isOpen_Ioo.mem_nhds hb₀] with b hb h_b_in_ideal
    have h1 : S.Y (J b₀) (u, b, h) = σ (L b) :=
      (h_intro_48 _ (hI b h_b_in_ideal).2).2.2.2 _ (frame_Y_is_root_root_continuity_and_factorization S h (hI b h_b_in_ideal).1 _) (by simpa [dist_eq_norm] using hb)
    exact (S.line u b h (hI b h_b_in_ideal).1).1.injOn (mem_univ _) (mem_univ _) ((left_kernel_of_one_minus_eps b h_b_in_ideal).trans h1.symm)
  have height_sum_bound_3 : ContinuousOn J (Ioo x₀ c') := fun b hb =>
    ContinuousAt.continuousWithinAt (tendsto_const_nhds.congr' ((ideal_sheaf_data_3 b hb).mono fun _ h => h.symm))
  set b₁ := (x₀ + c') / 2 with h_b1_def
  have hb₁ : b₁ ∈ Ioo x₀ c' := ⟨by rw [h_b1_def]; linarith, by rw [h_b1_def]; linarith⟩
  set v := J b₁
  have frame_derivative_formula : ∀ b ∈ Ioo x₀ c', S.Y v (u, b, h) = σ (L b) := fun b hb => by
    rw [show v = J b from isPreconnected_Ioo.constant height_sum_bound_3 hb₁ hb]; exact left_kernel_of_one_minus_eps b hb
  have h_dual_result_2 : right_limit_tendsto_condition S u z v := by
    have hlim : Tendsto (σ ∘ L) (𝓝 x₀) (𝓝 z.2) := by
      have := (h_derivation_in.continuousAt (is_open_n.mem_nhds hN)).tendsto.comp (hLc.tendsto x₀)
      rwa [h_sigma_cond] at this
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h_x_lt_c] with b hb
    exact (frame_derivative_formula b hb).symm
  have huniq : ∀ v', right_limit_tendsto_condition S u z v' → v' = v := fun v' hv' => by
    obtain ⟨b, hb, h_b_in_ideal⟩ := ((hv'.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))).and
      (Ioo_mem_nhdsGT h_x_lt_c)).exists
    have h1 : S.Y v' (u, b, h) = σ (L b) :=
      (h_intro_48 _ (hI b h_b_in_ideal).2).2.2.2 _ (frame_Y_is_root_root_continuity_and_factorization S h (hI b h_b_in_ideal).1 _) (by simpa [dist_eq_norm] using hb)
    exact (S.line u b h (hI b h_b_in_ideal).1).1.injOn (mem_univ _) (mem_univ _) (h1.trans (frame_derivative_formula b h_b_in_ideal).symm)
  refine ⟨⟨v, h_dual_result_2, huniq⟩, fun v₀ hv₀ => ?_⟩
  obtain rfl := huniq v₀ hv₀
  
  filter_upwards [Ioo_mem_nhdsGT h_x_lt_c] with b hb
  have hK : ∀ x ∈ Icc (x₀ - ρ / 2) b, L x ∈ N := fun x hx => h_rho_le_wide_d (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hb.2, min_le_right c (x₀ + ρ / 2)])
  have neighborhood_contain : ∀ᶠ p in 𝓝 (u, h), ∀ x ∈ Icc (x₀ - ρ / 2) b, (p.1, (⟨x, p.2⟩ : ℂ)) ∈ N :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
      (((continuous_fst.comp continuous_fst).prodMk (continuous_real_to_complex_embedding.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).tendsto ((u, h), x)).eventually
        (is_open_n.mem_nhds (hK x hx))
  
  have commutator_in_r : ∀ t, is_wth_power_form u b t := (hI b hb).1
  have hw₁ : ∀ᶠ w in 𝓝 (u, z), ∀ x ∈ Icc (x₀ - ρ / 2) b, (w.1, (⟨x, w.2.1.im⟩ : ℂ)) ∈ N :=
    (((continuous_fst.prodMk (Complex.continuous_im.comp (continuous_fst.comp continuous_snd))).tendsto
      (u, z))).eventually neighborhood_contain
  have hw₂ : ∀ᶠ w in 𝓝 (u, z), ∀ t, is_wth_power_form w.1 b t :=
    ((continuous_fst.prodMk continuous_const).tendsto (u, z)).eventually (S.line u b h commutator_in_r).2.2
  have hw₃ : ∀ᶠ w in 𝓝 (u, z), S.Y v (w.1, b, w.2.1.im) ∈ ball z.2 ε := by
    have hY : ContinuousAt (fun w : integral_data k d × ℂ × ℂ => S.Y v (w.1, b, w.2.1.im)) (u, z) :=
      ((S.line u b h commutator_in_r).2.1 v).comp (f := fun w : integral_data k d × ℂ × ℂ => (w.1, b, w.2.1.im)) (by fun_prop)
    refine hY.eventually (isOpen_ball.mem_nhds ?_)
    rw [mem_ball, dist_eq_norm]
    change ‖S.Y v (u, b, h) - z.2‖ < ε
    rw [frame_derivative_formula b hb]; linarith [(h_intro_48 _ (hI b hb).2).2.2.1]
  have hw₄ : ∀ᶠ w in 𝓝 (u, z), w.2.2 ∈ ball z.2 ε ∧ w.2.1.re ∈ Ioo (x₀ - ρ / 2) b := by
    have hc₂ : Continuous fun w : integral_data k d × ℂ × ℂ => (w.2.2, w.2.1.re) := by fun_prop
    have := (hc₂.tendsto (u, z)).eventually ((isOpen_ball.prod isOpen_Ioo).mem_nhds
      (show (z.2, z.1.re) ∈ ball z.2 ε ×ˢ Ioo (x₀ - ρ / 2) b from ⟨mem_ball_self hε, by linarith, hb.1⟩))
    exact this
  filter_upwards [hw₁, hw₂, hw₃, hw₄] with w hwt hwr hwy ⟨exists_lift_with_decomposition, hwl, hwb⟩ _ v' hv'
  
  have h_level_bounds := (eventually_near_x C.gram_fibre_conditions hk w.1 w.2.1.re).filter_mono
    (nhdsWithin_mono _ fun b hb => ne_of_gt hb)
  filter_upwards [h_level_bounds, Ioo_mem_nhdsGT hwb, hv'.eventually (isOpen_ball.mem_nhds exists_lift_with_decomposition)] with b' good_seq_property indicator_mul_alt_sum h_b_mul_v_in_span
  have gram_schmidt_norm_bound : ∀ x ∈ Icc b' b, (w.1, (⟨x, w.2.1.im⟩ : ℂ)) ∈ N := fun x hx =>
    hwt x ⟨by linarith [hx.1, indicator_mul_alt_sum.1, hwl], hx.2⟩
  have hadm : ext_is_good w.1 b' b w.2.1.im := ⟨indicator_mul_alt_sum.2.le, fun t => ⟨good_seq_property t, hwr t⟩, fun x hx => (h_intro_48 _ (gram_schmidt_norm_bound x hx)).1⟩
  refine ⟨hadm, ?_⟩
  obtain ⟨η, h_coeff_eq_8, norm_eq_3, h_eta_prop, h_weight_bounded⟩ := S.cross w.1 b' b w.2.1.im v' hadm
  have key : ∀ x ∈ Icc b' b, ‖η x - z.2‖ < ε → η x = σ (w.1, ⟨x, w.2.1.im⟩) := fun x hx hd =>
    (h_intro_48 _ (gram_schmidt_norm_bound x hx)).2.2.2 _ (norm_eq_3 x hx) hd
  have h_b_coe_eq : b' ∈ Icc b' b := ⟨le_rfl, indicator_mul_alt_sum.2.le⟩
  have h_place_height_2 : b ∈ Icc b' b := ⟨indicator_mul_alt_sum.2.le, le_rfl⟩
  have hstart : ‖η b' - z.2‖ < ε / 2 := by
    have hd : ‖η b' - z.2‖ < ε := by rw [h_eta_prop]; simpa [dist_eq_norm] using h_b_mul_v_in_span
    rw [key b' h_b_coe_eq hd]; exact (h_intro_48 _ (gram_schmidt_norm_bound b' h_b_coe_eq)).2.2.1
  have multi_index_state_construction : ‖η b - z.2‖ < ε := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc indicator_mul_alt_sum.2.le ((h_coeff_eq_8.sub continuousOn_const).norm)
      (show 3 * ε / 4 ∈ Icc ‖η b' - z.2‖ ‖η b - z.2‖ from ⟨by linarith, by linarith⟩)
    have h_norm_bound_16 : ‖η x - z.2‖ = 3 * ε / 4 := hxv
    have hxd : ‖η x - z.2‖ < ε := by linarith
    have h1 := (h_intro_48 _ (gram_schmidt_norm_bound x hx)).2.2.1
    rw [← key x hx hxd] at h1
    linarith
  have h1 : S.Y (S.M w.1 b' b w.2.1.im v') (w.1, b, w.2.1.im) = σ (w.1, ⟨b, w.2.1.im⟩) := by
    rw [← h_weight_bounded]; exact key b h_place_height_2 multi_index_state_construction
  have h2 : S.Y v (w.1, b, w.2.1.im) = σ (w.1, ⟨b, w.2.1.im⟩) :=
    (h_intro_48 _ (gram_schmidt_norm_bound b h_place_height_2)).2.2.2 _ (frame_Y_is_root_root_continuity_and_factorization S _ hwr _) (by simpa [dist_eq_norm] using hwy)
  exact (S.line w.1 b w.2.1.im hwr).1.injOn (mem_univ _) (mem_univ _) (h1.trans h2.symm)

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.valid_partition_main_estimates_and_descent

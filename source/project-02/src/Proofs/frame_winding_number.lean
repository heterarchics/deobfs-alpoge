import Proofs.braid_monodromy_axioms
import Proofs.root_continuous_selection
import Proofs.frame_root_continuity
import Proofs.ball_component_topology
import Proofs.connected_component_quotient

noncomputable section

open Set Filter Topology Metric Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

open frame_root_continuity analytic_root_selection_2

variable {k d : ℕ}

private def frame_local_root_continuity (S : Frame k d) (u : integral_data k d) (a b h h' r : ℝ) (β : ℂ) (z : ℂ × ℂ)
    (q : Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) : Prop :=
  ∃ ε > 0, ball z.1 ε ⊆ ball β r \ {β} ∧ ∃ g : ℂ → ℂ, ContinuousOn g (ball z.1 ε) ∧ g z.1 = z.2 ∧
    (∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T)) ∧
    (∀ T ∈ ball z.1 ε, β.re < T.re → ∃ j, g T = S.Y j (u, T.re, T.im) ∧ Quot.mk _ j = q) ∧
    (∀ T ∈ ball z.1 ε, T.re < β.re →
      ∃ i, g T = S.Y i (u, T.re, T.im) ∧ Quot.mk _ (S.M u a b h i) = q)

private theorem connected_components_cardinality_equality (hP : gram_and_fibre_conditions) (hC : frame_multiplicativity_continuity) (S : Frame k d)
    (u : integral_data k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (hasFDeriv_re_of_hasDerivAt : β.re ∈ Ioo a b)
    (hasFDeriv_im_of_hasDerivAt : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → is_wth_power_form u x t) (hr : 0 < r)
    (height_product_bound_height_invariance_and_dependence : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') :
    Nat.card (ConnectedComponents (u.def_X (ball β r \ {β}))) =
      Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) := by
  classical
  set E := u.def_X (ball β r \ {β}) with hE
  set Q := Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w with hQ
  have h_separation_3 : ∀ z, z ∈ E ↔ z.1 ∈ ball β r \ {β} ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2 :=
    fun z => Iff.rfl
  have h_card_icc : ∀ T ∈ ball β r, T.re ∈ Icc a b := fun T hT => Ioo_subset_Icc_self (height_product_bound_height_invariance_and_dependence T hT).1
  have has_deriv_at_smul_single : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ t, is_wth_power_form u T.re t :=
    fun T hT kernel_nonzero t => hreg _ (h_card_icc T hT) t (Or.inl kernel_nonzero)
  have hsep : ∀ T ∈ ball β r \ {β}, (u.F T).Separable := by
    rintro T ⟨hT, h_bound_121⟩
    have neg_low_s : T.re ≠ β.re ∨ T.im ∈ Icc h h' \ {β.im} := by
      by_cases continuous_dom_restrict : T.re = β.re
      · exact Or.inr ⟨Ioo_subset_Icc_self (height_product_bound_height_invariance_and_dependence T hT).2, fun continuous_dom_restrict_2 => h_bound_121 (Complex.ext continuous_dom_restrict continuous_dom_restrict_2)⟩
      · exact Or.inl continuous_dom_restrict
    simpa [is_wth_power_form] using hreg _ (h_card_icc T hT) T.im neg_low_s
  have h_not_in_singleton : ∀ T : ℂ, T.re ≠ β.re → T ∉ ({β} : Set ℂ) := fun T kernel_nonzero hT => kernel_nonzero (by rw [mem_singleton_iff.mp hT])
  have bounded_integral_power_and_root : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (u.F T).IsRoot (S.Y j (u, T.re, T.im)) :=
    fun T hT kernel_nonzero j => by simpa using frame_root_at_valid_x S u (has_deriv_at_smul_single T hT kernel_nonzero) (t := T.im) j
  have h_t2_in_e : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (T, S.Y j (u, T.re, T.im)) ∈ E :=
    fun T hT kernel_nonzero j => (h_separation_3 _).2 ⟨⟨hT, h_not_in_singleton T kernel_nonzero⟩, hsep T ⟨hT, h_not_in_singleton T kernel_nonzero⟩, bounded_integral_power_and_root T hT kernel_nonzero j⟩
  have h_surj_10 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ y, (u.F T).IsRoot y →
      ∃ j, S.Y j (u, T.re, T.im) = y :=
    fun T hT kernel_nonzero y hy => frame_root_surjective_Y S u (has_deriv_at_smul_single T hT kernel_nonzero) (by simpa using hy)
  have hinj : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j j',
      S.Y j (u, T.re, T.im) = S.Y j' (u, T.re, T.im) → j = j' :=
    fun T hT kernel_nonzero j j' j_eq_j_prime => frame_Y_injective_frame_root_continuity S u (has_deriv_at_smul_single T hT kernel_nonzero) j_eq_j_prime
  have h_ball_bound_4 : ∀ (P : Set ℂ), P ⊆ ball β r → (∀ T ∈ P, T.re ≠ β.re) → ∀ j,
      ContinuousOn (fun T : ℂ => S.Y j (u, T.re, T.im)) P :=
    fun P hP' kernel_nonzero j T hT => (frame_Y_continuous_at S u (has_deriv_at_smul_single T (hP' hT) (kernel_nonzero T hT)) j).continuousWithinAt
  have h_ball_re_bound : ∀ T T' : ℂ, |T'.re - T.re| ≤ dist T' T := fun T T' => by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hsq : ∀ (c : ℂ) (x t ε : ℝ), 0 < ε → |x - c.re| < ε → t = c.im → (⟨x, t⟩ : ℂ) ∈ ball c ε := by
    intro c x t ε hε hx ht
    apply dist_sq_lt_ball hε.le
    simp only [ht, sub_self]
    nlinarith [abs_nonneg (x - c.re), sq_abs (x - c.re)]
  have continuous_complex : ∀ c : ℝ, Continuous (fun x : ℝ => (⟨x, c⟩ : ℂ)) := fun c => by
    have : (fun x : ℝ => (⟨x, c⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have h_cone_gen_in_adjoin : ∀ T ∈ ball β r, β.re < T.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, β.re < T'.re := by
    intro T hT hlt
    refine ⟨min (T.re - β.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have continuous_dom_restrict : ∀ T' ∈ ball T (min (T.re - β.re) (r - dist T β)), β.re < T'.re := by
      intro T' hT'
      have h1 := h_ball_re_bound T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).2
      linarith
    refine ⟨fun T' hT' => ⟨?_, h_not_in_singleton T' (continuous_dom_restrict T' hT').ne'⟩, continuous_dom_restrict⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have h_ball_re_lt : ∀ T ∈ ball β r, T.re < β.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, T'.re < β.re := by
    intro T hT hlt
    refine ⟨min (β.re - T.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have continuous_dom_restrict : ∀ T' ∈ ball T (min (β.re - T.re) (r - dist T β)), T'.re < β.re := by
      intro T' hT'
      have h1 := h_ball_re_bound T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).1
      linarith
    refine ⟨fun T' hT' => ⟨?_, h_not_in_singleton T' (continuous_dom_restrict T' hT').ne⟩, continuous_dom_restrict⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have ball_real_part_lt : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      frame_local_root_continuity S u a b h h' r β (T, S.Y j (u, T.re, T.im)) (Quot.mk _ j) := by
    intro T hT hlt j
    obtain ⟨ε, hε, hB, hR⟩ := h_cone_gen_in_adjoin T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y j (u, T'.re, T'.im),
      h_ball_bound_4 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hR T' hT').ne') j, rfl,
      fun T' hT' => bounded_integral_power_and_root T' (hB hT').1 (hR T' hT').ne' j, fun T' _ _ => ⟨j, rfl, rfl⟩,
      fun T' hT' hlt' => absurd (hR T' hT') (not_lt.mpr hlt'.le)⟩
  have h_ball_re_bound_2 : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      frame_local_root_continuity S u a b h h' r β (T, S.Y i (u, T.re, T.im)) (Quot.mk _ (S.M u a b h i)) := by
    intro T hT hlt i
    obtain ⟨ε, hε, hB, hL⟩ := h_ball_re_lt T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y i (u, T'.re, T'.im),
      h_ball_bound_4 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hL T' hT').ne) i, rfl,
      fun T' hT' => bounded_integral_power_and_root T' (hB hT').1 (hL T' hT').ne i,
      fun T' hT' hlt' => absurd (hL T' hT') (not_lt.mpr hlt'.le), fun T' _ _ => ⟨i, rfl, rfl⟩⟩
  have hball : ∀ T ∈ ball β r \ {β}, ∃ ε > 0, ball T ε ⊆ ball β r \ {β} := fun T hT =>
    Metric.isOpen_iff.mp (isOpen_ball.sdiff isClosed_singleton) T hT
  have fourier_parity : ∀ z ∈ E, ∃ q, frame_local_root_continuity S u a b h h' r β z q := by
    intro z hz
    obtain ⟨⟨h_indexed_eq, snd_4⟩, hzs, hzr⟩ := (h_separation_3 z).1 hz
    rcases lt_trichotomy z.1.re β.re with hl | heq | hg
    · obtain ⟨i, hi⟩ := h_surj_10 z.1 h_indexed_eq hl.ne z.2 hzr
      have := h_ball_re_bound_2 z.1 h_indexed_eq hl i
      rw [hi] at this
      exact ⟨_, this⟩
    swap
    · obtain ⟨j, hj⟩ := h_surj_10 z.1 h_indexed_eq hg.ne' z.2 hzr
      have := ball_real_part_lt z.1 h_indexed_eq hg j
      rw [hj] at this
      exact ⟨_, this⟩
    obtain ⟨g, ε₀, hε₀, alg_elem_in_bot_over_alg_closed, h_cond, hgr, -⟩ := root_continuous_selection hP hk u hzs hzr
    obtain ⟨ε₁, hε₁, hB₁⟩ := hball z.1 ⟨h_indexed_eq, snd_4⟩
    set ε := min ε₀ ε₁ with set_eps
    have hε : 0 < ε := lt_min hε₀ hε₁
    have b_div_eps_nonneg : ball z.1 ε ⊆ ball β r \ {β} := (ball_subset_ball (min_le_right _ _)).trans hB₁
    have ball_subset_2 : ball z.1 ε ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_left _ _)
    have continuous_on_ball_2 : ContinuousOn g (ball z.1 ε) := alg_elem_in_bot_over_alg_closed.mono ball_subset_2
    have h_is_root_4 : ∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T) := fun T hT => hgr T (ball_subset_2 hT)
    have h_separable_8 : ∀ T ∈ ball z.1 ε, (u.F T).Separable := fun T hT => hsep T (b_div_eps_nonneg hT)
    set lie_algebra_padic_definitions : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩ with hTR
    set tower_monotone_upper : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩ with h_tl_upper_bound
    have in_ball_z_eps : lie_algebra_padic_definitions ∈ ball z.1 ε := hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
    have h_in_ball_2 : tower_monotone_upper ∈ ball z.1 ε := hsq _ _ _ _ hε
      (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith) rfl
    have re_lt_bound : β.re < lie_algebra_padic_definitions.re := by simp only [hTR]; linarith
    have re_lt_beta : tower_monotone_upper.re < β.re := by simp only [h_tl_upper_bound]; linarith
    set ball_halfplane_intersect := ball z.1 ε ∩ {T : ℂ | β.re < T.re}
    set intertwines_ad := ball z.1 ε ∩ {T : ℂ | T.re < β.re}
    have h_preconnected_3 : IsPreconnected ball_halfplane_intersect := ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    have is_preconnected : IsPreconnected intertwines_ad := ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
    obtain ⟨j, hj⟩ := h_surj_10 lie_algebra_padic_definitions (b_div_eps_nonneg in_ball_z_eps).1 re_lt_bound.ne' (g lie_algebra_padic_definitions) (h_is_root_4 lie_algebra_padic_definitions in_ball_z_eps)
    obtain ⟨i, hi⟩ := h_surj_10 tower_monotone_upper (b_div_eps_nonneg h_in_ball_2).1 re_lt_beta.ne (g tower_monotone_upper) (h_is_root_4 tower_monotone_upper h_in_ball_2)
    have period_pair_lattice : EqOn g (fun T : ℂ => S.Y j (u, T.re, T.im)) ball_halfplane_intersect :=
      analytic_identity_principle_on_preconnected_set hP hk u h_preconnected_3 (fun T hT => h_separable_8 T hT.1) (continuous_on_ball_2.mono inter_subset_left)
        (h_ball_bound_4 _ (fun T hT => (b_div_eps_nonneg hT.1).1) (fun T hT => hT.2.ne') j) (fun T hT => h_is_root_4 T hT.1)
        (fun T hT => bounded_integral_power_and_root T (b_div_eps_nonneg hT.1).1 hT.2.ne' j) ⟨in_ball_z_eps, re_lt_bound⟩ hj.symm
    have h_l_exists_2 : EqOn g (fun T : ℂ => S.Y i (u, T.re, T.im)) intertwines_ad :=
      analytic_identity_principle_on_preconnected_set hP hk u is_preconnected (fun T hT => h_separable_8 T hT.1) (continuous_on_ball_2.mono inter_subset_left)
        (h_ball_bound_4 _ (fun T hT => (b_div_eps_nonneg hT.1).1) (fun T hT => hT.2.ne) i) (fun T hT => h_is_root_4 T hT.1)
        (fun T hT => bounded_integral_power_and_root T (b_div_eps_nonneg hT.1).1 hT.2.ne i) ⟨h_in_ball_2, re_lt_beta⟩ hi.symm
    have im_ne_beta : z.1.im ≠ β.im := fun h' => snd_4 (mem_singleton_iff.mpr (Complex.ext heq h'))
    have gram_schmidt_norm_bound : ∀ (η : ℝ → ℂ), ContinuousOn η (Icc tower_monotone_upper.re lie_algebra_padic_definitions.re) →
        (∀ x ∈ Icc tower_monotone_upper.re lie_algebra_padic_definitions.re, (u.F ⟨x, z.1.im⟩).IsRoot (η x)) → η tower_monotone_upper.re = g tower_monotone_upper → η lie_algebra_padic_definitions.re = g lie_algebra_padic_definitions := by
      intro η h_coeff_eq_8 norm_eq_3 hη₁
      set lattice_reindexing_linear_maps := (fun x : ℝ => (⟨x, z.1.im⟩ : ℂ)) '' Icc tower_monotone_upper.re lie_algebra_padic_definitions.re
      have hHs : lattice_reindexing_linear_maps ⊆ ball z.1 ε := by
        rintro _ ⟨x, hx, rfl⟩
        refine hsq _ _ _ _ hε (abs_sub_lt_iff.mpr ⟨?_, ?_⟩) rfl
        · have := hx.2; simp only [hTR] at this; linarith
        · have := hx.1; simp only [h_tl_upper_bound] at this; linarith
      have h_continuous_on : IsPreconnected lattice_reindexing_linear_maps := isPreconnected_Icc.image _ (continuous_complex _).continuousOn
      have q_exists := analytic_identity_principle_on_preconnected_set hP hk u h_continuous_on (fun T hT => h_separable_8 T (hHs hT))
        (continuous_on_ball_2.mono hHs) (g₂ := fun T => η T.re)
        (h_coeff_eq_8.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (fun T hT => h_is_root_4 T (hHs hT)) (by rintro _ ⟨x, hx, rfl⟩; exact norm_eq_3 x hx)
        (T₀ := tower_monotone_upper) ⟨tower_monotone_upper.re, left_mem_Icc.mpr (by simp only [h_tl_upper_bound, hTR]; linarith), rfl⟩ hη₁.symm
      exact (q_exists ⟨lie_algebra_padic_definitions.re, right_mem_Icc.mpr (by simp only [h_tl_upper_bound, hTR]; linarith), rfl⟩).symm
    have h_first_component_11 := (b_div_eps_nonneg in_ball_z_eps).1
    have h_first_component_12 := (b_div_eps_nonneg h_in_ball_2).1
    have hq : (Quot.mk _ j : Q) = Quot.mk _ (S.M u a b h i) := by
      rcases lt_or_gt_of_ne im_ne_beta with hlo | hhi
      · obtain ⟨h_sieve_bound_2, hM⟩ := integral_invariance_below_singularity hC S u hk hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hreg (x₁ := tower_monotone_upper.re) (x₂ := lie_algebra_padic_definitions.re)
          (t := z.1.im) (height_product_bound_height_invariance_and_dependence tower_monotone_upper h_first_component_12).1.1.le re_lt_beta re_lt_bound (height_product_bound_height_invariance_and_dependence lie_algebra_padic_definitions h_first_component_11).1.2.le
          (height_product_bound_height_invariance_and_dependence z.1 h_indexed_eq).2.1.le hlo
        obtain ⟨η, h_coeff_eq_8, norm_eq_3, hη₁, hη₂⟩ := S.cross u tower_monotone_upper.re lie_algebra_padic_definitions.re z.1.im i h_sieve_bound_2
        have e1 : η lie_algebra_padic_definitions.re = g lie_algebra_padic_definitions := gram_schmidt_norm_bound η h_coeff_eq_8 norm_eq_3 (by rw [hη₁]; exact (h_l_exists_2 ⟨h_in_ball_2, re_lt_beta⟩).symm)
        have e2 : S.Y j (u, lie_algebra_padic_definitions.re, lie_algebra_padic_definitions.im) = S.Y (S.M u tower_monotone_upper.re lie_algebra_padic_definitions.re z.1.im i) (u, lie_algebra_padic_definitions.re, lie_algebra_padic_definitions.im) :=
          (period_pair_lattice ⟨in_ball_z_eps, re_lt_bound⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj lie_algebra_padic_definitions h_first_component_11 re_lt_bound.ne' _ _ e2, hM]
      · obtain ⟨h_sieve_bound_2, hM⟩ := integral_invariance_above_singularity hC S u hk hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hreg (x₁ := tower_monotone_upper.re) (x₂ := lie_algebra_padic_definitions.re)
          (t := z.1.im) (height_product_bound_height_invariance_and_dependence tower_monotone_upper h_first_component_12).1.1.le re_lt_beta re_lt_bound (height_product_bound_height_invariance_and_dependence lie_algebra_padic_definitions h_first_component_11).1.2.le
          hhi (height_product_bound_height_invariance_and_dependence z.1 h_indexed_eq).2.2.le
        obtain ⟨η, h_coeff_eq_8, norm_eq_3, hη₁, hη₂⟩ := S.cross u tower_monotone_upper.re lie_algebra_padic_definitions.re z.1.im i h_sieve_bound_2
        have e1 : η lie_algebra_padic_definitions.re = g lie_algebra_padic_definitions := gram_schmidt_norm_bound η h_coeff_eq_8 norm_eq_3 (by rw [hη₁]; exact (h_l_exists_2 ⟨h_in_ball_2, re_lt_beta⟩).symm)
        have e2 : S.Y j (u, lie_algebra_padic_definitions.re, lie_algebra_padic_definitions.im) = S.Y (S.M u tower_monotone_upper.re lie_algebra_padic_definitions.re z.1.im i) (u, lie_algebra_padic_definitions.re, lie_algebra_padic_definitions.im) :=
          (period_pair_lattice ⟨in_ball_z_eps, re_lt_bound⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj lie_algebra_padic_definitions h_first_component_11 re_lt_bound.ne' _ _ e2, hM]
        exact (Quot.sound (by simp)).symm
    refine ⟨Quot.mk _ j, ε, hε, b_div_eps_nonneg, g, continuous_on_ball_2, h_cond, h_is_root_4, fun T hT hlt => ⟨j, period_pair_lattice ⟨hT, hlt⟩, rfl⟩,
      fun T hT hlt => ⟨i, h_l_exists_2 ⟨hT, hlt⟩, hq.symm⟩⟩
  have implies_euclidean_plane : ∀ z ∈ E, ∀ q₁ q₂, frame_local_root_continuity S u a b h h' r β z q₁ → frame_local_root_continuity S u a b h h' r β z q₂ →
      q₁ = q₂ := by
    intro z hz q₁ q₂ ⟨ε₁, hε₁, hB₁, g₁, hc₁, hz₁, hr₁, hR₁, hL₁⟩ ⟨ε₂, hε₂, hB₂, g₂, hc₂, hz₂, hr₂, hR₂, hL₂⟩
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hs₁ : ball z.1 ε ⊆ ball z.1 ε₁ := ball_subset_ball (min_le_left _ _)
    have hs₂ : ball z.1 ε ⊆ ball z.1 ε₂ := ball_subset_ball (min_le_right _ _)
    have q_exists : EqOn g₁ g₂ (ball z.1 ε) :=
      analytic_identity_principle_on_preconnected_set hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB₁ (hs₁ hT))) (hc₁.mono hs₁) (hc₂.mono hs₂) (fun T hT => hr₁ T (hs₁ hT))
        (fun T hT => hr₂ T (hs₂ hT)) (mem_ball_self hε) (hz₁.trans hz₂.symm)
    by_cases beta_re_le_z_re : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have beta_re_lt_t_re : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j₁, e₁, rfl⟩ := hR₁ T (hs₁ hT) beta_re_lt_t_re
      obtain ⟨j₂, e₂, rfl⟩ := hR₂ T (hs₂ hT) beta_re_lt_t_re
      rw [hinj T (hB₁ (hs₁ hT)).1 beta_re_lt_t_re.ne' j₁ j₂ (e₁.symm.trans ((q_exists hT).trans e₂))]
    · rw [not_le] at beta_re_le_z_re
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have beta_re_lt_t_re : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i₁, e₁, rfl⟩ := hL₁ T (hs₁ hT) beta_re_lt_t_re
      obtain ⟨i₂, e₂, rfl⟩ := hL₂ T (hs₂ hT) beta_re_lt_t_re
      rw [hinj T (hB₁ (hs₁ hT)).1 beta_re_lt_t_re.ne i₁ i₂ (e₁.symm.trans ((q_exists hT).trans e₂))]
  have lie_adj_intertwining : ∀ z ∈ E, ∀ q, frame_local_root_continuity S u a b h h' r β z q →
      ∀ᶠ z' in 𝓝 z, z' ∈ E → frame_local_root_continuity S u a b h h' r β z' q := by
    intro z hz q ⟨ε, hε, hB, g, hc, h_cond, hr', hR, hL⟩
    obtain ⟨-, hzs, hzr⟩ := (h_separation_3 z).1 hz
    obtain ⟨g₀, ε₀, hε₀, hc₀, hz₀, hr₀, h_u0_le_u⟩ := root_continuous_selection hP hk u hzs hzr
    set δ := min ε ε₀
    have hδ : 0 < δ := lt_min hε hε₀
    have hs : ball z.1 δ ⊆ ball z.1 ε := ball_subset_ball (min_le_left _ _)
    have hs₀ : ball z.1 δ ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_right _ _)
    have q_exists : EqOn g g₀ (ball z.1 δ) :=
      analytic_identity_principle_on_preconnected_set hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB (hs hT))) (hc.mono hs) (hc₀.mono hs₀) (fun T hT => hr' T (hs hT))
        (fun T hT => hr₀ T (hs₀ hT)) (mem_ball_self hδ) (h_cond.trans hz₀.symm)
    have h1 : ∀ᶠ z' in 𝓝 z, z'.1 ∈ ball z.1 δ :=
      (continuous_fst.tendsto z).eventually (ball_mem_nhds z.1 hδ)
    filter_upwards [h1, h_u0_le_u] with z' h_z2_eq_gz1 h_eq_compose h_z_eq_gz
    have h_z2_eq_g_z1 : z'.2 = g z'.1 := (h_eq_compose ((h_separation_3 z').1 h_z_eq_gz).2.2).trans (q_exists h_z2_eq_gz1).symm
    have hd : dist z'.1 z.1 < ε := (mem_ball.mp h_z2_eq_gz1).trans_le (min_le_left _ _)
    have hsub : ball z'.1 (ε - dist z'.1 z.1) ⊆ ball z.1 ε := ball_subset_ball' (by linarith)
    exact ⟨ε - dist z'.1 z.1, by linarith, hsub.trans hB, g, hc.mono hsub, h_z2_eq_g_z1.symm,
      fun T hT => hr' T (hsub hT), fun T hT => hR T (hsub hT), fun T hT => hL T (hsub hT)⟩
  have : Nonempty Q := ⟨Quot.mk _ ⟨0, hk⟩⟩
  let c : ℂ × ℂ → Q := fun z => Classical.epsilon (frame_local_root_continuity S u a b h h' r β z)
  have h_root_continuity : ∀ z ∈ E, frame_local_root_continuity S u a b h h' r β z (c z) := fun z hz =>
    Classical.epsilon_spec (fourier_parity z hz)
  have homogenized_eval_eq_b_pow_D_eval_div : ∀ z ∈ E, ∀ q, frame_local_root_continuity S u a b h h' r β z q → c z = q := fun z hz q hq =>
    implies_euclidean_plane z hz _ _ (h_root_continuity z hz) hq
  have hloc : ∀ z ∈ E, ∀ᶠ z' in 𝓝[E] z, c z' = c z := by
    intro z hz
    filter_upwards [nhdsWithin_le_nhds (lie_adj_intertwining z hz _ (h_root_continuity z hz)), self_mem_nhdsWithin]
      with w hw pow_in_set
    exact homogenized_eval_eq_b_pow_D_eval_div w pow_in_set _ (hw pow_in_set)
  set p : ℂ := ⟨β.re + r / 2, β.im⟩ with hp
  have h_not_in_ball : p ∈ ball β r := hsq _ _ _ _ hr (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
  have hpre : β.re < p.re := by show β.re < β.re + r / 2; linarith
  let base : Fin k → ℂ × ℂ := fun j => (p, S.Y j (u, p.re, p.im))
  have hbase : ∀ j, base j ∈ E := fun j => h_t2_in_e p h_not_in_ball hpre.ne' j
  have h_coeff_eq_5 : ∀ j, c (base j) = Quot.mk _ j := fun j => homogenized_eval_eq_b_pow_D_eval_div _ (hbase j) _ (ball_real_part_lt p h_not_in_ball hpre j)
  have reduce_polynomial_identity_to_S : ∀ i j, (S.M u a b h' * (S.M u a b h)⁻¹) i = j →
      base j ∈ connectedComponentIn E (base i) := fun i j hij =>
    cocycle_weight_difference.right_of_beta_component_connectivity hC S u hk hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hreg height_product_bound_height_invariance_and_dependence hpre h_not_in_ball ⟨1, by simpa using hij⟩
  have h_valuation_filtration : ∀ {x y w : ℂ × ℂ}, y ∈ connectedComponentIn E x → w ∈ connectedComponentIn E y →
      w ∈ connectedComponentIn E x := fun h1 h2 => by rwa [connectedComponentIn_eq h1]
  have ball_re_bound : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      base j ∈ connectedComponentIn E (T, S.Y j (u, T.re, T.im)) := by
    intro T hT hlt j
    have h_continuous_on : IsPreconnected (ball β r ∩ {T : ℂ | β.re < T.re}) :=
      ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    exact graph_in_same_component h_continuous_on
      (h_ball_bound_4 _ (fun T hT => hT.1) (fun T hT => hT.2.ne') j)
      (fun T hT => h_t2_in_e T hT.1 hT.2.ne' j) ⟨hT, hlt⟩ ⟨h_not_in_ball, hpre⟩
  have h_re_lt : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      base (S.M u a b h i) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
    intro T hT hlt i
    set graph_subalgebra : ℂ := ⟨β.re - r / 2, β.im - r / 2⟩ with hpL
    set growth_bound_extraction : ℂ := ⟨β.re + r / 2, β.im - r / 2⟩ with h_has_fderiv_2
    have norm_inv_two_real_le_one : (r / 2) ^ 2 + (r / 2) ^ 2 < r ^ 2 := by nlinarith
    have in_ball_2 : graph_subalgebra ∈ ball β r := dist_sq_lt_ball hr.le (by simp only [hpL]; ring_nf; ring_nf at norm_inv_two_real_le_one; linarith)
    have h_in_ball : growth_bound_extraction ∈ ball β r := dist_sq_lt_ball hr.le (by simp only [h_has_fderiv_2]; ring_nf; ring_nf at norm_inv_two_real_le_one; linarith)
    have h_re_lt_beta : graph_subalgebra.re < β.re := by show β.re - r / 2 < β.re; linarith
    have real_part_lt : β.re < growth_bound_extraction.re := by show β.re < β.re + r / 2; linarith
    have h1 : (graph_subalgebra, S.Y i (u, graph_subalgebra.re, graph_subalgebra.im)) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
      have h_continuous_on : IsPreconnected (ball β r ∩ {T : ℂ | T.re < β.re}) :=
        ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
      exact graph_in_same_component h_continuous_on
        (h_ball_bound_4 _ (fun T hT => hT.1) (fun T hT => hT.2.ne) i)
        (fun T hT => h_t2_in_e T hT.1 hT.2.ne i) ⟨hT, hlt⟩ ⟨in_ball_2, h_re_lt_beta⟩
    obtain ⟨h_sieve_bound_2, hM⟩ := integral_invariance_below_singularity hC S u hk hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hreg (x₁ := graph_subalgebra.re) (x₂ := growth_bound_extraction.re)
      (t := β.im - r / 2) (height_product_bound_height_invariance_and_dependence graph_subalgebra in_ball_2).1.1.le h_re_lt_beta real_part_lt (height_product_bound_height_invariance_and_dependence growth_bound_extraction h_in_ball).1.2.le
      (height_product_bound_height_invariance_and_dependence graph_subalgebra in_ball_2).2.1.le (by linarith)
    obtain ⟨η, h_coeff_eq_8, norm_eq_3, hη₁, hη₂⟩ := S.cross u graph_subalgebra.re growth_bound_extraction.re (β.im - r / 2) i h_sieve_bound_2
    set lattice_reindexing_linear_maps := (fun x : ℝ => (⟨x, β.im - r / 2⟩ : ℂ)) '' Icc graph_subalgebra.re growth_bound_extraction.re
    have hHs : ∀ T ∈ lattice_reindexing_linear_maps, T ∈ ball β r \ {β} := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨dist_sq_lt_ball hr.le ?_, fun h_last_17 => ?_⟩
      · have hx1 := hx.1; have hx2 := hx.2
        simp only [hpL, h_has_fderiv_2] at hx1 hx2
        have : (x - β.re) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith
        show (x - β.re) ^ 2 + (β.im - r / 2 - β.im) ^ 2 < r ^ 2
        nlinarith
      · have := congrArg Complex.im (mem_singleton_iff.mp h_last_17)
        simp at this; linarith
    have h2 : (growth_bound_extraction, η growth_bound_extraction.re) ∈ connectedComponentIn E (graph_subalgebra, η graph_subalgebra.re) :=
      graph_in_same_component (f := fun T => η T.re)
        (isPreconnected_Icc.image _ (continuous_complex _).continuousOn)
        (h_coeff_eq_8.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (by rintro _ ⟨x, hx, rfl⟩; exact (h_separation_3 _).2 ⟨hHs _ ⟨x, hx, rfl⟩, hsep _ (hHs _ ⟨x, hx, rfl⟩), norm_eq_3 x hx⟩)
        ⟨graph_subalgebra.re, left_mem_Icc.mpr (by linarith), rfl⟩ ⟨growth_bound_extraction.re, right_mem_Icc.mpr (by linarith), rfl⟩
    rw [hη₁, hη₂, hM] at h2
    exact h_valuation_filtration h1 (h_valuation_filtration h2 (ball_re_bound growth_bound_extraction h_in_ball real_part_lt _))
  have hcover : ∀ z ∈ E, ∃ j, base j ∈ connectedComponentIn E z := by
    intro z hz
    obtain ⟨q, ε, hε, hB, g, alg_elem_in_bot_over_alg_closed, h_cond, hgr, hR, hL⟩ := fourier_parity z hz
    have h_extra_hypothesis : ∀ T ∈ ball z.1 ε, (T, g T) ∈ connectedComponentIn E z := by
      intro T hT
      have := graph_in_same_component (convex_ball z.1 ε).isPreconnected alg_elem_in_bot_over_alg_closed
        (fun T hT => (h_separation_3 _).2 ⟨hB hT, hsep T (hB hT), hgr T hT⟩) (mem_ball_self hε) hT
      rwa [h_cond] at this
    by_cases beta_re_le_z_re : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have beta_re_lt_t_re : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j, hj, -⟩ := hR T hT beta_re_lt_t_re
      have := h_extra_hypothesis T hT
      rw [hj] at this
      exact ⟨j, h_valuation_filtration this (ball_re_bound T (hB hT).1 beta_re_lt_t_re j)⟩
    · rw [not_le] at beta_re_le_z_re
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have beta_re_lt_t_re : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i, hi, -⟩ := hL T hT beta_re_lt_t_re
      have := h_extra_hypothesis T hT
      rw [hi] at this
      exact ⟨_, h_valuation_filtration this (h_re_lt T (hB hT).1 beta_re_lt_t_re i)⟩
  exact connected_components_via_quotient.card_connected_components_eq_card_quot c hloc base hbase h_coeff_eq_5 reduce_polynomial_identity_to_S hcover

private theorem punctured_nhds_ball_containment {a b h h' : ℝ} {β : ℂ} (hasFDeriv_re_of_hasDerivAt : β.re ∈ Ioo a b)
    (hasFDeriv_im_of_hasDerivAt : β.im ∈ Ioo h h') :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h' := by
  have h₀ : 0 < min (min (β.re - a) (b - β.re)) (min (β.im - h) (h' - β.im)) := by
    simp only [lt_min_iff, sub_pos]; exact ⟨⟨hasFDeriv_re_of_hasDerivAt.1, hasFDeriv_re_of_hasDerivAt.2⟩, hasFDeriv_im_of_hasDerivAt.1, hasFDeriv_im_of_hasDerivAt.2⟩
  filter_upwards [Ioo_mem_nhdsGT h₀] with r ⟨hr, hr₀⟩
  refine ⟨hr, fun T hT => ?_⟩
  have hd : dist T β < r := mem_ball.mp hT
  have h1 : |T.re - β.re| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have h2 : |T.im - β.im| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hm := lt_min_iff.mp hr₀
  have hm1 := lt_min_iff.mp hm.1
  have exponential_inverse_for_level_two := lt_min_iff.mp hm.2
  obtain ⟨witness_exists_7, h1b⟩ := abs_sub_lt_iff.mp (h1.trans_lt hd)
  obtain ⟨h_abs_bound_2, h2b⟩ := abs_sub_lt_iff.mp (h2.trans_lt hd)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem frame_winding_number_implication : covering_and_frame_props_imply_winding_number_connectivity := by
  intro hP hC k d S u a b h h' β hk hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hreg
  refine ⟨?_, ?_⟩
  · filter_upwards [punctured_nhds_ball_containment hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt] with r ⟨hr, height_product_bound_height_invariance_and_dependence⟩
    exact connected_components_cardinality_equality hP hC S u hk hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hreg hr height_product_bound_height_invariance_and_dependence
  · filter_upwards [punctured_nhds_ball_containment hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt] with r ⟨hr, height_product_bound_height_invariance_and_dependence⟩
    intro x t j j' hT hx hj
    split_ifs at hj with hlt
    · exact cocycle_weight_difference.left_of_beta_component_connectivity hC S u hk hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hreg height_product_bound_height_invariance_and_dependence hlt hT hj
    · exact cocycle_weight_difference.right_of_beta_component_connectivity hC S u hk hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt hreg height_product_bound_height_invariance_and_dependence
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx)) hT hj

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy

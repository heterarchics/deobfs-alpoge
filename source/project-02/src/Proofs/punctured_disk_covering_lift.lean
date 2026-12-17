import Proofs.box_twist_implication_chain

open Set Filter Topology Metric Complex

namespace bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition

theorem punctured_disk_lifts_to_covering_space : local_lift_punctured_disk := by
  intro X Z G _ _ _ _ p σ r hP hσ hC
  choose pre hpre using fun x : X => hP.surj x (mem_univ x)
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨fun s => pre (σ s), ?_, fun s => hpre _⟩
    rw [ball_eq_empty.mpr hr, empty_sdiff]
    exact continuousOn_empty _
  set H : Set ℂ := {w | w.re < Real.log r} with hH
  have h_open_2 : IsOpen H := isOpen_lt continuous_re continuous_const
  have exp_nilpotent_intertiner : ∀ w ∈ H, exp w ∈ ball (0 : ℂ) r \ {0} := by
    intro w hw
    refine ⟨?_, exp_ne_zero w⟩
    rw [mem_ball_zero_iff, norm_exp]
    calc Real.exp w.re < Real.exp (Real.log r) := Real.exp_lt_exp.mpr hw
      _ = r := Real.exp_log hr
  have kernel_nonzero : ∀ s ∈ ball (0 : ℂ) r \ {0}, s ≠ 0 := fun s hs => by simpa using hs.2
  have nonvanishing_log_representation : ∀ s ∈ ball (0 : ℂ) r \ {0}, log s ∈ H := by
    intro s hs
    have h := hs.1
    rw [mem_ball_zero_iff] at h
    show (log s).re < Real.log r
    rw [log_re]
    exact Real.log_lt_log (norm_pos_iff.mpr (kernel_nonzero s hs)) h
  have hmem : ((Real.log r - 1 : ℝ) : ℂ) ∈ H := by simp [hH]
  have : ContractibleSpace H := (convex_halfSpace_re_lt (Real.log r)).contractibleSpace ⟨_, hmem⟩
  have : LocallyPathConnectedSpace H := h_open_2.locallyPathConnectedSpace
  have block_to_move_alt : IsCoveringMap p := isCoveringMap_iff_isCoveringMapOn_univ.mpr hP.covering
  let f : C(H, X) := ⟨fun w => σ (exp w),
    hσ.comp_continuous (continuous_exp.comp continuous_subtype_val) fun w => exp_nilpotent_intertiner w w.2⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := block_to_move_alt.existsUnique_continuousMap_lifts f ⟨_, hmem⟩ (pre _) (hpre _)
  have h_nested_poly_bounded : ∀ w : H, p (F w) = σ (exp w) := fun w => congr_fun hF w
  have hT : ∀ w ∈ H, w + 2 * Real.pi * I ∈ H := fun w hw => by simpa [hH] using hw
  let T : H → H := fun w => ⟨w + 2 * Real.pi * I, hT w w.2⟩
  have h_continuous_4 : Continuous T := (continuous_subtype_val.add continuous_const).subtype_mk _
  have h_cd_positive : ∀ w : H, p (F (T w)) = p (F w) := fun w => by
    rw [h_nested_poly_bounded, h_nested_poly_bounded]
    exact congrArg σ (exp_periodic w.1)
  obtain ⟨g, hg, -⟩ := hP.trans (F ⟨_, hmem⟩) (F (T ⟨_, hmem⟩)) (mem_univ _) (h_cd_positive _)
  have hshift : ∀ w, F (T w) = g • F w := by
    have := block_to_move_alt.eq_of_comp_eq (F.continuous.comp h_continuous_4) ((hP.cont g).comp F.continuous)
      (funext fun w => by simp only [Function.comp_apply, hP.inv, h_cd_positive]) ⟨_, hmem⟩ hg.symm
    exact fun w => congr_fun this w
  obtain ⟨ρ, w_rho_exists, h_delta_bound_3, hρr⟩ := (hC.and (Ioo_mem_nhdsGT hr)).exists
  have rho_in_w : ∀ θ : ℝ, (Real.log ρ : ℂ) + θ * I ∈ H := fun θ => by
    simpa [hH] using Real.log_lt_log h_delta_bound_3 hρr
  let γ : ℝ → Z := fun θ => F ⟨_, rho_in_w θ⟩
  have h_continuous_2 : Continuous γ :=
    F.continuous.comp ((continuous_const.add (continuous_ofReal.mul continuous_const)).subtype_mk _)
  have hg1 : g = 1 := by
    refine w_rho_exists γ h_continuous_2.continuousOn (fun θ _ => ?_) g ?_
    · show p (F _) = _
      rw [h_nested_poly_bounded]
      congr 1
      rw [circleMap, exp_add, ← ofReal_exp, Real.exp_log h_delta_bound_3, zero_add]
    · have : (⟨_, rho_in_w (2 * Real.pi)⟩ : H) = T ⟨_, rho_in_w 0⟩ := Subtype.ext (by
        simp only [T]
        push_cast
        ring)
      show F _ = g • F _
      rw [this, hshift]
  classical
  let derivation_map : ℂ → Z := fun w => if h : w ∈ H then F ⟨w, h⟩ else pre (σ 0)
  have term_youazy : ∀ w (h : w ∈ H), derivation_map w = F ⟨w, h⟩ := fun w h => dite_eq_left h
  have factorization_eq_2 : Function.Periodic derivation_map (2 * Real.pi * I) := by
    intro w
    by_cases h : w ∈ H
    · rw [term_youazy w h, term_youazy _ (hT w h)]
      have := hshift ⟨w, h⟩
      rwa [hg1, one_smul] at this
    · have h' : w + 2 * Real.pi * I ∉ H := by simpa [hH] using h
      simp only [derivation_map, dite_eq_right h, dite_eq_right h']
  have h_continuous_on_3 : ContinuousOn derivation_map H := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext w
    exact term_youazy w w.2
  let τ : ℂ → Z := fun s => if s ∈ ball (0 : ℂ) r \ {0} then derivation_map (log s) else pre (σ s)
  have hτ : ∀ s ∈ ball (0 : ℂ) r \ {0}, τ s = derivation_map (log s) := fun s hs => ite_eq_left hs
  have h_tau_exp : ∀ w ∈ H, τ (exp w) = derivation_map w := by
    intro w hw
    rw [hτ _ (exp_nilpotent_intertiner w hw)]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (exp_log (exp_ne_zero w))
    rw [hn, factorization_eq_2.int_mul n w]
  refine ⟨τ, ?_, fun s => ?_⟩
  · have hD : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
    rw [continuousOn_open_iff hD]
    intro t ht
    have : ball (0 : ℂ) r \ {0} ∩ τ ⁻¹' t = exp '' (H ∩ derivation_map ⁻¹' t) := by
      ext s
      constructor
      · rintro ⟨hs, hst⟩
        refine ⟨log s, ⟨nonvanishing_log_representation s hs, ?_⟩, exp_log (kernel_nonzero s hs)⟩
        show derivation_map (log s) ∈ t
        rw [← hτ s hs]
        exact hst
      · rintro ⟨w, ⟨hw, hwt⟩, rfl⟩
        refine ⟨exp_nilpotent_intertiner w hw, ?_⟩
        show τ (exp w) ∈ t
        rw [h_tau_exp w hw]
        exact hwt
    rw [this]
    exact isOpenMap_exp _ ((continuousOn_open_iff h_open_2).mp h_continuous_on_3 t ht)
  · by_cases hs : s ∈ ball (0 : ℂ) r \ {0}
    · rw [hτ s hs, term_youazy _ (nonvanishing_log_representation s hs), h_nested_poly_bounded]
      exact congrArg σ (exp_log (kernel_nonzero s hs))
    · simp only [τ, ite_eq_right hs, hpre]

end bounded_height_framework.height_bound_conjectures_2.step_finite_decomposition

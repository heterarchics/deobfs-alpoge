module
public import Proofs.cusp_form_integral_decay
public import Proofs.cusp_form_slash_invariance_2
public import Proofs.cusp_form_q_expansion_3
public import Proofs.exponential_series_bound
public import Proofs.modular_domain_measurable
public import Proofs.strip_decomposition
public import Proofs.cusp_form_degree_sum

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma exp_neg_four_pi_le_one_eighth : exp (-4 * π) ≤ 1 / 8 := by
  have h1 : 4 * π + 1 ≤ exp (4 * π) := Real.add_one_le_exp _
  have h2 : (8 : ℝ) ≤ exp (4 * π) := by linarith [Real.pi_gt_three]
  rw [show -4 * π = -(4 * π) by ring, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

private lemma four_times_exp_neg_four_pi_le_half : 4 * ENNReal.ofReal (exp (-4 * π)) ≤ 1 / 2 := by
  have h : 4 * ENNReal.ofReal (exp (-4 * π)) = ENNReal.ofReal (4 * exp (-4 * π)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [h, h2]
  exact ENNReal.ofReal_le_ofReal (by linarith [exp_neg_four_pi_le_one_eighth])

private lemma absorption_inequality {P L c : ℝ≥0∞} (hP : P ≠ ⊤) (hc : c ≤ 1 / 2)
    (h : P ≤ L + c * P) : P ≤ 2 * L := by
  have h1 : c * P ≤ P / 2 := by
    calc c * P ≤ 1 / 2 * P := by gcongr
      _ = P / 2 := by rw [one_div, ENNReal.div_eq_inv_mul]
  have h3 : P / 2 ≤ L := by
    have := tsub_le_iff_right.mpr (h.trans (add_le_add le_rfl h1))
    rwa [ENNReal.sub_half hP] at this
  calc P = P / 2 + P / 2 := (ENNReal.add_halves P).symm
    _ = 2 * (P / 2) := (two_mul _).symm
    _ ≤ 2 * L := by gcongr

theorem main_theorem_path_b_holds : main_theorem_path_b := by
  intro h_intro_var_39 h_module M f hM
  have omega1_relation : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have sl2z_positive : ∀ (γ : SL(2, ℤ)) (Y : ℝ), 0 < Y →
      squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (horizon_strip_region M Y) ≠ ⊤ := by
    intro γ Y hY
    obtain ⟨b, corollary_Q, hb⟩ := cusp_form_slash_has_qexpansion hM f γ
    exact (h_intro_var_39 _ M Y b omega1_relation hY corollary_Q hb).2
  have h_norm_bound_6 : ∀ Y : ℝ, horizon_strip_region 1 Y ⊆ horizon_strip_region M Y := fun Y τ hτ ↦
    ⟨hτ.1, lt_of_lt_of_le hτ.2.1 hM1, hτ.2.2⟩
  have hcover : ∀ (h : ℍ → ℂ) (Y : ℝ),
      squared_norm_integral h (ModularGroup.fd ∩ {τ | Y ≤ τ.im}) ≤
        squared_norm_integral h (horizon_strip_region 1 Y) + squared_norm_integral (h ∣[(2 : ℤ)] ModularGroup.T⁻¹) (horizon_strip_region 1 Y) := by
    intro h Y
    calc squared_norm_integral h (ModularGroup.fd ∩ {τ | Y ≤ τ.im})
        ≤ squared_norm_integral h (horizon_strip_region 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' horizon_strip_region 1 Y) :=
          subset_mono _ (fundamentalDomain_covered_by_strip Y)
      _ ≤ _ := outerMeasure_union_subadditive _ _ _
      _ = _ := by rw [h_module h ModularGroup.T⁻¹ _ (measurable_set_upper_half_plane_image 1 Y)]
  have hfd : ∀ σ : SL(2, ℤ) ⧸ Gamma0 M,
      squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ≠ ⊤ := by
    intro σ
    have hY : (0 : ℝ) < 1 / 2 := by norm_num
    have hsub : ModularGroup.fd ⊆ ModularGroup.fd ∩ {τ | 1 / 2 ≤ τ.im} :=
      fun τ hτ ↦ ⟨hτ, fundamentalDomain_im_lower_bound hτ⟩
    refine ne_top_of_le_ne_top ?_ ((subset_mono _ hsub).trans (hcover _ _))
    rw [← SlashAction.slash_mul]
    exact ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top (sl2z_positive _ _ hY) (subset_mono _ (h_norm_bound_6 _)),
        ne_top_of_le_ne_top (sl2z_positive _ _ hY) (subset_mono _ (h_norm_bound_6 _))⟩
  have hP := cusp_form_degree_sum_formula hM f hfd
  refine ⟨hP, ?_⟩
  rw [hP]
  set P := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd
    with h_p_def_2
  have p_ne_top : P ≠ ⊤ := hP ▸ ENNReal.ofReal_ne_top
  have h_eval_eq_4 : ∀ Y : ℝ,
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (horizon_strip_region M Y) =
        M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (horizon_strip_region 1 Y) := by
    intro Y
    simp_rw [integral_strip_decomposition _ M Y]
    have hs := fun (g : ℍ → ℂ) (γ : SL(2, ℤ)) ↦ h_module g γ _ (measurable_set_upper_half_plane_image 1 Y)
    simp_rw [← hs]
    rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
    simp_rw [cusp_form_slash_sum_invariance f _ (fun h ↦ squared_norm_integral h (horizon_strip_region 1 Y))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have house_one_le_one_house_function_and_theta_polynomials : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (horizon_strip_region 1 1) ≤ 2 * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd +
            squared_norm_integral (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T) ModularGroup.fd) := by
          refine ENNReal.tsum_le_tsum fun σ ↦ ?_
          refine (subset_mono _ strip_covered_by_fundamentalDomain).trans ((outerMeasure_union_subadditive _ _ _).trans ?_)
          rw [h_module _ ModularGroup.T _ modular_group_fd_image_measurable]
      _ = 2 * P := by
          rw [ENNReal.tsum_add, cusp_form_slash_sum_invariance f _ (fun h ↦ squared_norm_integral h ModularGroup.fd)]
          exact (two_mul P).symm
  have norm_sq_sum_eq : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (horizon_strip_region M (2 * M)) ≤
        ENNReal.ofReal (exp (-4 * π)) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (horizon_strip_region M 1) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun σ ↦ ?_
    obtain ⟨b, corollary_Q, hb⟩ := cusp_form_slash_has_qexpansion hM f (σ.out)⁻¹
    rw [(h_intro_var_39 _ M (2 * M) b omega1_relation (by positivity) corollary_Q hb).1, (h_intro_var_39 _ M 1 b omega1_relation one_pos corollary_Q hb).1]
    exact exponential_series_bound M hM b
  set E := ENNReal.ofReal (exp (-4 * π)) with hE
  set X := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
    squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (horizon_strip_region 1 (2 * M)) with hX
  have h_max_bound_2 : X ≤ 2 * E * P := by
    have h_max_pos_2 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have key : (M : ℝ≥0∞) * X ≤ M * (2 * E * P) := by
      calc (M : ℝ≥0∞) * X = _ := (h_eval_eq_4 _).symm
        _ ≤ E * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (horizon_strip_region M 1) := norm_sq_sum_eq
        _ = E * (M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (horizon_strip_region 1 1)) := by
            rw [h_eval_eq_4 1]
        _ ≤ E * (M * (2 * P)) := by gcongr
        _ = M * (2 * E * P) := by ring
    exact (ENNReal.mul_le_mul_iff_right h_max_pos_2 (ENNReal.natCast_ne_top M)).mp key
  have htail : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | 2 * M ≤ τ.im}) ≤
        4 * E * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (horizon_strip_region 1 (2 * M)) +
            squared_norm_integral (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T⁻¹)
              (horizon_strip_region 1 (2 * M))) :=
          ENNReal.tsum_le_tsum fun σ ↦ hcover _ _
      _ = 2 * X := by
          rw [ENNReal.tsum_add,
            cusp_form_slash_sum_invariance f _ (fun h ↦ squared_norm_integral h (horizon_strip_region 1 (2 * M)))]
          exact (two_mul X).symm
      _ ≤ 2 * (2 * E * P) := by gcongr
      _ = 4 * E * P := by ring
  have hsplit : P ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      squared_norm_integral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) +
        4 * E * P := by
    refine le_trans ?_ (add_le_add le_rfl htail)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun σ ↦ (subset_mono _ ?_).trans (outerMeasure_union_subadditive _ _ _)
    intro τ hτ
    rcases le_total τ.im (2 * M) with h | h
    · exact Or.inl ⟨hτ, h⟩
    · exact Or.inr ⟨hτ, h⟩
  exact absorption_inequality p_ne_top four_times_exp_neg_four_pi_le_half hsplit

end valuation_height_bounds_4

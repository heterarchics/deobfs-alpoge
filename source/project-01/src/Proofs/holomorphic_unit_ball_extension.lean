import Mathlib

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework_2.main_multivariable_approximation.scaled_path_estimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma scaled_point_in_unit_ball {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) :
    ((2 * σ - σ ^ 2 : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 ∧ (1 - σ) ^ 2 ≤ 1 - ‖((2 * σ - σ ^ 2 : ℝ) : ℂ) * z‖ := by
  obtain ⟨h0, h1⟩ := hσ
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  have ht : 0 ≤ 2 * σ - σ ^ 2 := by nlinarith
  have hn : ‖((2 * σ - σ ^ 2 : ℝ) : ℂ) * z‖ ≤ 2 * σ - σ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    nlinarith [norm_nonneg z]
  refine ⟨?_, by nlinarith⟩
  rw [mem_ball_zero_iff]
  nlinarith

private lemma chain_rule_scaled_path {X : ℂ → E} (hd : DifferentiableOn ℂ X (ball 0 1)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => X (((2 * s - s ^ 2 : ℝ) : ℂ) * z))
      ((((2 - 2 * σ : ℝ) : ℂ) * z) • deriv X (((2 * σ - σ ^ 2 : ℝ) : ℂ) * z)) σ := by
  have hw := (scaled_point_in_unit_ball hz hσ).1
  have hX : HasDerivAt X (deriv X _) _ :=
    ((hd _ hw).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hγ : HasDerivAt (fun s : ℝ => ((2 * s - s ^ 2 : ℝ) : ℂ) * z) (((2 - 2 * σ : ℝ) : ℂ) * z) σ := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s - s ^ 2) (2 - 2 * σ) σ := by
      exact (((hasDerivAt_id σ).const_mul 2).sub (hasDerivAt_pow 2 σ)).congr_deriv (by simp)
    simpa using (h1.ofReal_comp).mul_const z
  have := (hX.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt σ hγ
  simpa [Function.comp_def] using this

private lemma derivative_norm_bound_along_path {X : ℂ → E} {M : ℝ} (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 * (1 - ‖z‖) ≤ M * ‖X z‖ ^ 2)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) :
    ‖(((2 - 2 * σ : ℝ) : ℂ) * z) • deriv X (((2 * σ - σ ^ 2 : ℝ) : ℂ) * z)‖ ≤
      2 * Real.sqrt (max M 0) * ‖X (((2 * σ - σ ^ 2 : ℝ) : ℂ) * z)‖ := by
  obtain ⟨hw, hle⟩ := scaled_point_in_unit_ball hz hσ
  set w := ((2 * σ - σ ^ 2 : ℝ) : ℂ) * z
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  have h1 : 0 ≤ 1 - σ := by linarith [hσ.2]
  have hbw := hb w hw
  have hm : M * ‖X w‖ ^ 2 ≤ max M 0 * ‖X w‖ ^ 2 := by gcongr; exact le_max_left _ _
  have hlhs : ‖(((2 - 2 * σ : ℝ) : ℂ) * z) • deriv X w‖ ≤ 2 * (1 - σ) * ‖deriv X w‖ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h2 : (2 - 2 * σ) * ‖z‖ ≤ 2 * (1 - σ) := by nlinarith
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  refine hlhs.trans ?_
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  simp only [mul_pow]
  rw [Real.sq_sqrt (le_max_right _ _)]
  have := sq_nonneg (‖deriv X w‖)
  nlinarith

private lemma exponential_norm_bounds_along_path {X : ℂ → E} {M : ℝ} (hd : DifferentiableOn ℂ X (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 * (1 - ‖z‖) ≤ M * ‖X z‖ ^ 2)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) :
    ‖X 0‖ * Real.exp (-(2 * Real.sqrt (max M 0))) ≤ ‖X (((2 * σ - σ ^ 2 : ℝ) : ℂ) * z)‖ ∧
      ‖X (((2 * σ - σ ^ 2 : ℝ) : ℂ) * z)‖ ≤ ‖X 0‖ * Real.exp (2 * Real.sqrt (max M 0)) := by
  set K := 2 * Real.sqrt (max M 0)
  have hK : 0 ≤ K := by positivity
  set f : ℝ → E := fun s => X (((2 * s - s ^ 2 : ℝ) : ℂ) * z)
  set f' : ℝ → E := fun s => (((2 - 2 * s : ℝ) : ℂ) * z) • deriv X (((2 * s - s ^ 2 : ℝ) : ℂ) * z)
  have hsub : ∀ s ∈ Icc (0 : ℝ) σ, s ∈ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt hσ.2⟩
  have fderiv_of_smooth_map_differentiable : ∀ s ∈ Icc (0 : ℝ) σ, HasDerivAt f (f' s) s := fun s hs => chain_rule_scaled_path hd hz (hsub s hs)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ s ∈ Icc (0 : ℝ) σ, ‖f' s‖ ≤ K * ‖f s‖ := fun s hs => derivative_norm_bound_along_path hb hz (hsub s hs)
  have rational_in_zmultiples_implies_zero : f 0 = X 0 := by simp [f]
  have h_sigma_exists_2 : 0 ≤ σ := hσ.1
  have hσ1 : σ ≤ 1 := hσ.2.le
  constructor
  · set g : ℝ → E := fun τ => f (σ - τ)
    have hgd : ∀ τ ∈ Icc (0 : ℝ) σ, HasDerivAt g (-f' (σ - τ)) τ := fun τ hτ =>
      HasDerivAt.comp_const_sub σ τ (fderiv_of_smooth_map_differentiable _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
    have := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (f' := fun τ => -f' (σ - τ)) (δ := ‖f σ‖)
      (K := K) (ε := 0) (a := 0) (b := σ)
      (fun τ hτ => (hgd τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hgd τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (by simp [g])
      (fun τ hτ => by
        have h := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (σ - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        simpa [g] using h) σ ⟨h_sigma_exists_2, le_rfl⟩
    rw [gronwallBound_ε0] at this
    simp only [g, sub_self, sub_zero, rational_in_zmultiples_implies_zero] at this
    have he : Real.exp (K * σ) ≤ Real.exp K := Real.exp_le_exp.2 (by nlinarith)
    have h1 : ‖X 0‖ ≤ ‖f σ‖ * Real.exp K := this.trans (by gcongr)
    calc ‖X 0‖ * Real.exp (-K) ≤ ‖f σ‖ * Real.exp K * Real.exp (-K) := by gcongr
      _ = ‖f σ‖ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · have := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := ‖X 0‖)
      (K := K) (ε := 0) (a := 0) (b := σ)
      (fun s hs => (fderiv_of_smooth_map_differentiable s hs).continuousAt.continuousWithinAt)
      (fun s hs => (fderiv_of_smooth_map_differentiable s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by rw [rational_in_zmultiples_implies_zero])
      (fun s hs => by simpa using homogeneous_poly_eval_bound_galois_valuation_analytic_structure s (Ico_subset_Icc_self hs)) σ ⟨h_sigma_exists_2, le_rfl⟩
    rw [gronwallBound_ε0, sub_zero] at this
    refine this.trans ?_
    gcongr
    nlinarith

private lemma lipschitz_bound_along_path {X : ℂ → E} {M : ℝ} (hd : DifferentiableOn ℂ X (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 * (1 - ‖z‖) ≤ M * ‖X z‖ ^ 2)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {σ σ' : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) (hσ' : σ' ∈ Ico (0 : ℝ) 1) :
    ‖X (((2 * σ' - σ' ^ 2 : ℝ) : ℂ) * z) - X (((2 * σ - σ ^ 2 : ℝ) : ℂ) * z)‖ ≤
      2 * Real.sqrt (max M 0) * ‖X 0‖ * Real.exp (2 * Real.sqrt (max M 0)) * |σ' - σ| := by
  set K := 2 * Real.sqrt (max M 0)
  set f : ℝ → E := fun s => X (((2 * s - s ^ 2 : ℝ) : ℂ) * z)
  set f' : ℝ → E := fun s => (((2 - 2 * s : ℝ) : ℂ) * z) • deriv X (((2 * s - s ^ 2 : ℝ) : ℂ) * z)
  have key : ∀ a b, a ∈ Ico (0 : ℝ) 1 → b ∈ Ico (0 : ℝ) 1 → a ≤ b → ‖f b - f a‖ ≤ K * ‖X 0‖ * Real.exp K * (b - a) := by
    intro a b ha hb' hab
    have hsub : ∀ s ∈ Icc a b, s ∈ Ico (0 : ℝ) 1 := fun s hs => ⟨ha.1.trans hs.1, hs.2.trans_lt hb'.2⟩
    refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := f')
      (fun s hs => (chain_rule_scaled_path hd hz (hsub s hs)).hasDerivWithinAt) (fun s hs => ?_) b ⟨hab, le_rfl⟩
    have h1 := derivative_norm_bound_along_path hb hz (hsub s (Ico_subset_Icc_self hs))
    have h2 := (exponential_norm_bounds_along_path hd hb hz (hsub s (Ico_subset_Icc_self hs))).2
    calc ‖f' s‖ ≤ K * ‖f s‖ := h1
      _ ≤ K * (‖X 0‖ * Real.exp K) := by gcongr
      _ = K * ‖X 0‖ * Real.exp K := by ring
  rcases le_total σ σ' with h | h
  · rw [abs_of_nonneg (by linarith)]
    exact key σ σ' hσ hσ' h
  · rw [norm_sub_rev, abs_of_nonpos (by linarith), neg_sub]
    exact key σ' σ hσ' hσ h

theorem continuous_nonvanishing_extension [CompleteSpace E] {X : ℂ → E} {M : ℝ} {S : Set E} (hS : IsClosed S)
    (hd : DifferentiableOn ℂ X (ball 0 1)) (h_step_cond : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) (h0 : X 0 ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 * (1 - ‖z‖) ≤ M * ‖X z‖ ^ 2) :
    ∃ Y : ℂ → E, ContinuousOn Y (closedBall 0 1) ∧ EqOn Y X (ball 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ S ∧ Y z ≠ 0) ∧ ∃ B, ∀ z ∈ closedBall (0 : ℂ) 1, ‖Y z‖ ≤ B := by
  set K := 2 * Real.sqrt (max M 0)
  set L := K * ‖X 0‖ * Real.exp K
  have hL : 0 ≤ L := by positivity
  set t : ℕ → ℝ := fun k => (k : ℝ) / (k + 1)
  have ht : ∀ k, t k ∈ Ico (0 : ℝ) 1 := fun k => ⟨by positivity, by
    rw [div_lt_one (by positivity)]; linarith⟩
  have flat_subproperty_from_valuation_separation : ∀ k, 1 - t k = 1 / (k + 1) := fun k => by
    simp only [t]; field_simp; ring
  set G : ℕ → ℂ → E := fun k z => X (((2 * t k - t k ^ 2 : ℝ) : ℂ) * z)
  have hlip : ∀ k m, ∀ z ∈ closedBall (0 : ℂ) 1, ‖G k z - G m z‖ ≤ L * (1 / (k + 1) + 1 / (m + 1)) := by
    intro k m z hz
    refine (lipschitz_bound_along_path hd hb hz (ht m) (ht k)).trans ?_
    gcongr
    rw [abs_le]
    constructor <;> linarith [flat_subproperty_from_valuation_separation k, flat_subproperty_from_valuation_separation m, (ht k).2, (ht m).2, (ht k).1, (ht m).1]
  have hU : UniformCauchySeqOn G atTop (closedBall 0 1) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro e he
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * L / e)
    refine ⟨N₀, fun m hm k hk z hz => ?_⟩
    rw [dist_eq_norm]
    refine (hlip m k z hz).trans_lt ?_
    have hN : (0 : ℝ) < N₀ + 1 := by positivity
    have hm' : 1 / ((m : ℝ) + 1) ≤ 1 / (N₀ + 1) :=
      one_div_le_one_div_of_le hN (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / (N₀ + 1) :=
      one_div_le_one_div_of_le hN (by exact_mod_cast Nat.add_le_add_right hk 1)
    have h2 : 2 * L < e * (N₀ + 1) := by
      rw [div_lt_iff₀ he] at hN₀; nlinarith
    calc L * (1 / (m + 1) + 1 / (k + 1)) ≤ L * (2 / (N₀ + 1)) := by
          rw [show (2 : ℝ) / (N₀ + 1) = 1 / (N₀ + 1) + 1 / (N₀ + 1) by ring]; gcongr
      _ < e := by rw [mul_div_assoc', div_lt_iff₀ hN]; linarith
  set Y : ℂ → E := fun z => limUnder atTop fun k => G k z
  have hlim : ∀ z ∈ closedBall (0 : ℂ) 1, Tendsto (fun k => G k z) atTop (𝓝 (Y z)) := fun z hz =>
    (hU.cauchySeq hz).tendsto_limUnder
  have h_continuous_on_5 : ∀ k, ContinuousOn (G k) (closedBall 0 1) := fun k =>
    hd.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
      fun z hz => (scaled_point_in_unit_ball hz (ht k)).1
  have hc : ContinuousOn Y (closedBall 0 1) :=
    (hU.tendstoUniformlyOn_of_tendsto hlim).continuousOn (Frequently.of_forall h_continuous_on_5)
  have h_log_height_nonneg_4 : 0 < ‖X 0‖ * Real.exp (-K) := by positivity
  refine ⟨Y, hc, fun z hz => ?_, fun z hz => ⟨?_, ?_⟩, ‖X 0‖ * Real.exp K, fun z hz => ?_⟩
  · have height_one_spectrum_of_maximal : Tendsto t atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
    have hγ : Tendsto (fun k => (((2 * t k - t k ^ 2 : ℝ) : ℂ) * z)) atTop (𝓝 z) := by
      have hc' : Continuous fun s : ℝ => ((2 * s - s ^ 2 : ℝ) : ℂ) * z := by fun_prop
      have h := (hc'.tendsto 1).comp height_one_spectrum_of_maximal
      norm_num [Function.comp_def] at h
      simpa using h
    have h_xc_apply : ContinuousAt X z := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
    exact tendsto_nhds_unique (hlim z (ball_subset_closedBall hz)) (h_xc_apply.tendsto.comp hγ)
  · exact hS.mem_of_tendsto (hlim z hz) (Eventually.of_forall fun k => h_step_cond _ (scaled_point_in_unit_ball hz (ht k)).1)
  · have independent_on_Z : ‖X 0‖ * Real.exp (-K) ≤ ‖Y z‖ :=
      ge_of_tendsto' (hlim z hz).norm fun k => (exponential_norm_bounds_along_path hd hb hz (ht k)).1
    exact norm_pos_iff.1 (h_log_height_nonneg_4.trans_le independent_on_Z)
  · exact le_of_tendsto' (hlim z hz).norm fun k => (exponential_norm_bounds_along_path hd hb hz (ht k)).2

end bounded_height_framework_2.main_multivariable_approximation.scaled_path_estimates

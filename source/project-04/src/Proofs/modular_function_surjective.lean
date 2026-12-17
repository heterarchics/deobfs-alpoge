module
public import Proofs.j_invariant_sl2z_2
public import Proofs.modular_j_derivative
public import Proofs.j_invariant_growth_bound

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma j_function_complex_agreement (τ : ℍ) : modular_j_invariant_ratio (ofComplex (τ : ℂ)) = modular_j_invariant_ratio τ := by
  rw [ofComplex_apply]

private lemma j_function_analytic :
    AnalyticOnNhd ℂ (fun z : ℂ => modular_j_invariant_ratio (ofComplex z)) {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_upperHalfPlaneSet
  exact (derivative_of_j_invariant ⟨z, hz⟩).differentiableAt.differentiableWithinAt

private lemma j_function_unbounded (r : ℝ) : ∃ τ : ℍ, r < log⁺ ‖modular_j_invariant_ratio τ‖ := by
  set t : ℝ := max 1 (|r| + 101) with ht
  have height_eq_one_when_in_ring : 1 ≤ t := le_max_left _ _
  have algebraic_integral_closure_valuation_characterization : |r| + 101 ≤ t := le_max_right _ _
  have hpos : 0 < (Complex.I * t).im := by simp; linarith
  let τ : ℍ := ⟨Complex.I * t, hpos⟩
  have hfd : τ ∈ ModularGroup.fd := by
    refine ⟨?_, ?_⟩
    · change 1 ≤ normSq (Complex.I * t)
      rw [normSq_mul, normSq_I, normSq_ofReal]
      nlinarith
    · change |(Complex.I * t).re| ≤ 1 / 2
      simp
  have hasFDeriv_im_of_hasDerivAt : τ.im = t := by
    change (Complex.I * t).im = t
    simp
  have h := j_invariant_growth_bound_valuation_height_bounds_5_2 τ hfd
  rw [hasFDeriv_im_of_hasDerivAt] at h
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  refine ⟨τ, ?_⟩
  have h1 := (abs_le.1 h).1
  have h2 : t ≤ 2 * π * t := by nlinarith
  linarith [le_abs_self r]

private lemma j_function_range_open : IsOpen (Set.range modular_j_invariant_ratio) := by
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_im_gt 0).isPreconnected
  rcases j_function_analytic.is_constant_or_isOpen hU with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := j_function_unbounded (log⁺ ‖w‖)
    have := hw τ τ.im_pos
    rw [j_function_complex_agreement] at this
    rw [this] at hτ
    exact lt_irrefl _ hτ
  · have himage : (fun z : ℂ => modular_j_invariant_ratio (ofComplex z)) '' {z : ℂ | 0 < z.im} = Set.range modular_j_invariant_ratio := by
      ext w
      constructor
      · rintro ⟨z, -, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨τ, τ.im_pos, j_function_complex_agreement τ⟩
    rw [← himage]
    exact h _ subset_rfl isOpen_upperHalfPlaneSet
private lemma j_function_range_closed : IsClosed (Set.range modular_j_invariant_ratio) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨x, hxS, hxw⟩ := mem_closure_iff_seq_limit.1 hw
  choose τ hτ using hxS
  choose g hg using fun n => ModularGroup.exists_smul_mem_fd (τ n)
  set σ : ℕ → ℍ := fun n => g n • τ n with hσ
  have h_val_ge_one : ∀ n, modular_j_invariant_ratio (σ n) = x n := fun n => by rw [hσ, j_invariant_sl2z_invariance_valuation_height_bounds_5_2, hτ]
  obtain ⟨B, hB⟩ := hxw.norm.bddAbove_range
  have hxB : ∀ n, ‖x n‖ ≤ B := fun n => hB ⟨n, rfl⟩
  set C : ℝ := log⁺ B + 100 with hC
  have valuation_compat_4 : 0 ≤ C := by have := posLog_nonneg (x := B); linarith
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  have him_le : ∀ n, (σ n).im ≤ C := fun n => by
    have h := (abs_le.1 (j_invariant_growth_bound_valuation_height_bounds_5_2 (σ n) (hg n))).1
    have nonvanishing_log_representation : log⁺ ‖modular_j_invariant_ratio (σ n)‖ ≤ log⁺ B := by
      rw [h_val_ge_one]
      exact posLog_le_posLog (by linarith [norm_nonneg (x n)]) (hxB n)
    have hpos := (σ n).im_pos
    have h2 : (σ n).im ≤ 2 * π * (σ n).im := by nlinarith
    linarith
  have him_ge : ∀ n, 1 / 2 ≤ (σ n).im := fun n => by
    have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd (hg n)
    have hpos := (σ n).im_pos
    nlinarith
  have hmem : ∀ n, (σ n : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2 + C) := fun n => by
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have hasFDeriv_re_of_hasDerivAt := (hg n).2
    have continuous_dom_restrict : |(σ n : ℂ).re| ≤ 1 / 2 := hasFDeriv_re_of_hasDerivAt
    have continuous_dom_restrict_2 : |(σ n : ℂ).im| ≤ C := by
      change |(σ n).im| ≤ C
      rw [abs_of_pos (σ n).im_pos]
      exact him_le n
    linarith
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have ha : 1 / 2 ≤ a.im :=
    ge_of_tendsto ((Complex.continuous_im.tendsto a).comp hlim)
      (Eventually.of_forall fun n => him_ge (φ n))
  let τ₀ : ℍ := ⟨a, by linarith⟩
  have h₁ : Tendsto (fun n => modular_j_invariant_ratio (σ (φ n))) atTop (𝓝 (modular_j_invariant_ratio τ₀)) := by
    have hc := (derivative_of_j_invariant τ₀).continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, j_function_complex_agreement] using hc
  have h₂ : Tendsto (fun n => modular_j_invariant_ratio (σ (φ n))) atTop (𝓝 w) := by
    simpa only [Function.comp_def, h_val_ge_one] using hxw.comp hφ.tendsto_atTop
  exact ⟨τ₀, tendsto_nhds_unique h₁ h₂⟩

theorem j_function_surjective_valuation_height_bounds_5 : Function.Surjective modular_j_invariant_ratio :=
  Set.range_eq_univ.1 (IsClopen.eq_univ ⟨j_function_range_closed, j_function_range_open⟩
    (Set.range_nonempty modular_j_invariant_ratio))

end valuation_height_bounds_4

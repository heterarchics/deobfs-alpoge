import Mathlib

noncomputable section

open Metric Complex Set Filter Topology MeasureTheory Real

namespace bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.divided_slopes_chain_rule.iterated_divided_slopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def iterated_divided_slope (k : ℕ) (g : ℂ → E) : ℂ → E := (fun f => dslope f 0)^[k] g

theorem iterated_divided_slope_succ (k : ℕ) (g : ℂ → E) :
    iterated_divided_slope (k + 1) g = dslope (iterated_divided_slope k g) 0 :=
  Function.iterate_succ_apply' _ _ _

theorem taylor_expansion_divided_slopes (g : ℂ → E) (t : ℂ) :
    g t = g 0 + t • iterated_divided_slope 1 g 0 + t ^ 2 • iterated_divided_slope 2 g 0 + t ^ 3 • iterated_divided_slope 3 g t := by
  have key : ∀ f : ℂ → E, f t = f 0 + t • dslope f 0 t := fun f => by
    have := sub_smul_dslope f 0 t
    simp only [sub_zero] at this
    rw [this]; abel
  have h1 : iterated_divided_slope 1 g = dslope g 0 := rfl
  have h2 : iterated_divided_slope 2 g = dslope (dslope g 0) 0 := rfl
  have h3 : iterated_divided_slope 3 g = dslope (dslope (dslope g 0) 0) 0 := rfl
  rw [h1, h2, h3, key g, key (dslope g 0), key (dslope (dslope g 0) 0)]
  simp only [smul_add, smul_smul, pow_succ, pow_zero, one_mul, mul_assoc, add_assoc]

theorem iterated_divided_slope_differentiable [CompleteSpace E] {g : ℂ → E} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (k : ℕ) : DifferentiableOn ℂ (iterated_divided_slope k g) (ball 0 R) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    rw [iterated_divided_slope_succ]
    exact (differentiableOn_dslope (ball_mem_nhds 0 hR)).2 ih

theorem iterated_divided_slope_bound [CompleteSpace E] {g : ℂ → E} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hM : ∀ s ∈ closedBall (0 : ℂ) r, ‖g s‖ ≤ M) (k : ℕ) :
    ∀ s ∈ closedBall (0 : ℂ) r, ‖iterated_divided_slope k g s‖ ≤ 2 ^ k * M / r ^ k := by
  induction k with
  | zero => simpa [iterated_divided_slope] using hM
  | succ k ih =>
    have hR : 0 < R := hr.trans hrR
    have hd : DifferentiableOn ℂ (iterated_divided_slope (k + 1) g) (ball 0 R) :=
      iterated_divided_slope_differentiable hR hg (k + 1)
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : DiffContOnCl ℂ (iterated_divided_slope (k + 1) g) (ball 0 r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hr.ne']
      exact hd.mono (closedBall_subset_ball hrR)
    intro s hs
    rw [← closure_ball _ hr.ne'] at hs
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat ?_ hs
    intro z hz
    rw [frontier_ball _ hr.ne'] at hz
    have hzr : ‖z‖ = r := by simpa using hz
    have norm_nonneg_z : z ≠ 0 := by
      rintro rfl
      simp at hzr
      linarith
    rw [iterated_divided_slope_succ, dslope_of_ne _ norm_nonneg_z, slope_def_module, sub_zero, norm_smul, norm_inv, hzr]
    have h1 := ih z (sphere_subset_closedBall hz)
    have h2 := ih 0 (mem_closedBall_self hr.le)
    calc r⁻¹ * ‖iterated_divided_slope k g z - iterated_divided_slope k g 0‖
        ≤ r⁻¹ * (2 ^ k * M / r ^ k + 2 ^ k * M / r ^ k) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ = 2 ^ (k + 1) * M / r ^ (k + 1) := by
          field_simp
          ring

theorem iterated_divided_slope_cauchy_integral [CompleteSpace E] {g : ℂ → E} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (k : ℕ) :
    (2 * π * I : ℂ)⁻¹ • (∮ z in C(0, r), (z ^ (k + 1))⁻¹ • g z) = iterated_divided_slope k g 0 := by
  induction k generalizing g with
  | zero =>
    have h := (hg.mono (closedBall_subset_ball hrR)).circleIntegral_sub_inv_smul (w := 0) (mem_ball_self hr)
    simp only [sub_zero] at h
    simp only [zero_add, pow_one, h, iterated_divided_slope, Function.iterate_zero, id]
    rw [inv_smul_smul₀ two_pi_I_ne_zero]
  | succ k ih =>
    have hR : 0 < R := hr.trans hrR
    have hd : DifferentiableOn ℂ (dslope g 0) (ball 0 R) :=
      (differentiableOn_dslope (ball_mem_nhds 0 hR)).2 hg
    have is_match_at : iterated_divided_slope (k + 1) g = iterated_divided_slope k (dslope g 0) :=
      Function.iterate_succ_apply _ _ _
    rw [is_match_at, ← ih hd]
    congr 1
    have h_sphere_subset : sphere (0 : ℂ) r ⊆ ball 0 R := sphere_subset_closedBall.trans (closedBall_subset_ball hrR)
    have kernel_nonzero : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun z hz => by
      rintro rfl
      simp at hz
      linarith
    have deriv_continuous_2 : ContinuousOn (dslope g 0) (sphere 0 r) := hd.continuousOn.mono h_sphere_subset
    have hinv : ∀ m : ℕ, ContinuousOn (fun z : ℂ => (z ^ m)⁻¹) (sphere 0 r) := fun m =>
      (continuousOn_id.pow m).inv₀ (fun z hz => pow_ne_zero _ (kernel_nonzero z hz))
    calc ∮ z in C(0, r), (z ^ (k + 1 + 1))⁻¹ • g z
        = ∮ z in C(0, r), ((z ^ (k + 1 + 1))⁻¹ • g 0 + (z ^ (k + 1))⁻¹ • dslope g 0 z) := by
          apply circleIntegral.integral_congr hr.le
          intro z hz
          have norm_nonneg_z := kernel_nonzero z hz
          have h := sub_smul_dslope g 0 z
          simp only [sub_zero] at h
          have hg' : g z = g 0 + z • dslope g 0 z := by rw [h]; abel
          have e : (z ^ (k + 1 + 1))⁻¹ * z = (z ^ (k + 1))⁻¹ := by
            rw [pow_succ]
            field_simp
          simp only
          rw [hg', smul_add, smul_smul, e]
      _ = (∮ z in C(0, r), (z ^ (k + 1 + 1))⁻¹ • g 0) + ∮ z in C(0, r), (z ^ (k + 1))⁻¹ • dslope g 0 z :=
          circleIntegral.integral_add (((hinv _).smul continuousOn_const).circleIntegrable hr.le)
            (((hinv _).smul deriv_continuous_2).circleIntegrable hr.le)
      _ = ∮ z in C(0, r), (z ^ (k + 1))⁻¹ • dslope g 0 z := by
          rw [circleIntegral.integral_smul_const]
          have h0 : (∮ z in C(0, r), (z ^ (k + 1 + 1))⁻¹) = 0 := by
            have := circleIntegral.integral_sub_zpow_of_ne (n := -((k + 1 + 1 : ℕ) : ℤ)) (by omega) 0 0 r
            simp only [sub_zero, zpow_neg, zpow_natCast] at this
            exact this
          rw [h0, zero_smul, zero_add]

theorem differentiate_contour_integral [CompleteSpace E] {G G' : ℂ → ℂ → E} {r ε b : ℝ} {w₀ : ℂ} (hr : 0 ≤ r) (hε : 0 < ε)
    (hG : ∀ z ∈ sphere (0 : ℂ) r, ∀ w ∈ ball w₀ ε, HasDerivAt (G z) (G' z w) w)
    (hb : ∀ z ∈ sphere (0 : ℂ) r, ∀ w ∈ ball w₀ ε, ‖G' z w‖ ≤ b)
    (hc : ∀ w ∈ ball w₀ ε, ContinuousOn (fun z => G z w) (sphere 0 r))
    (hc' : ContinuousOn (fun z => G' z w₀) (sphere 0 r)) :
    HasDerivAt (fun w => ∮ z in C(0, r), G z w) (∮ z in C(0, r), G' z w₀) w₀ := by
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ sphere (0 : ℂ) r := fun θ => circleMap_mem_sphere 0 hr θ
  have hcd : Continuous (deriv (circleMap (0 : ℂ) r)) := by
    have : deriv (circleMap (0 : ℂ) r) = fun θ => circleMap 0 r θ * I := funext (deriv_circleMap 0 r)
    rw [this]
    exact (continuous_circleMap 0 r).mul continuous_const
  have hnd : ∀ θ : ℝ, ‖deriv (circleMap (0 : ℂ) r) θ‖ = |r| := fun θ => by
    simp [deriv_circleMap]
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0)
    (b := 2 * π) (F := fun w θ => deriv (circleMap 0 r) θ • G (circleMap 0 r θ) w)
    (F' := fun w θ => deriv (circleMap 0 r) θ • G' (circleMap 0 r θ) w) (bound := fun _ => |r| * b)
    (ball_mem_nhds w₀ hε)
    (by
      filter_upwards [ball_mem_nhds w₀ hε] with w hw
      exact (hcd.smul ((hc w hw).comp_continuous (continuous_circleMap 0 r) hmem)).aestronglyMeasurable)
    ((hcd.smul ((hc w₀ (mem_ball_self hε)).comp_continuous (continuous_circleMap 0 r) hmem)).intervalIntegrable _ _)
    ((hcd.smul (hc'.comp_continuous (continuous_circleMap 0 r) hmem)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ _ w hw => by
      rw [norm_smul, hnd]
      exact mul_le_mul_of_nonneg_left (hb _ (hmem θ) w hw) (abs_nonneg r))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ w hw => (hG _ (hmem θ) w hw).const_smul _)
  simpa only [circleIntegral] using key.2

end bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.divided_slopes_chain_rule.iterated_divided_slopes

import Mathlib

open MeasureTheory Metric Set MvPolynomial Filter Topology
open scoped ContDiff

namespace bounded_height_framework_2.main_multivariable_approximation.harmonic_polynomial_approx.stone_weierstrass_approximation

variable {d : ℕ}

private def embed_option_sigma (i : Fin d) : C(EuclideanSpace ℝ (Fin d), ℝ) :=
  ⟨fun x => x i, by fun_prop⟩

private theorem aeval_equals_eval_stone_weierstrass_approximation (P : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    aeval embed_option_sigma P x = eval (fun i => x i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, embed_option_sigma]

private theorem coordinate_projections_separate_points :
    (aeval (R := ℝ) (embed_option_sigma (d := d))).range.SeparatesPoints := by
  intro x y hxy
  have : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hxy (by ext i; exact h i)
  obtain ⟨i, hi⟩ := this
  exact ⟨_, ⟨embed_option_sigma i, ⟨X i, by simp⟩, rfl⟩, by simpa [embed_option_sigma] using hi⟩

private theorem stone_weierstrass_approximation_2 (f : C(EuclideanSpace ℝ (Fin d), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin d) ℝ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      |eval (fun i => x i) P - f x| < ε := by
  obtain ⟨g, ⟨P, rfl⟩, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    coordinate_projections_separate_points f (isCompact_closedBall 0 1) hε
  exact ⟨P, fun x hx => by simpa [aeval_equals_eval_stone_weierstrass_approximation, Real.norm_eq_abs] using hg x hx⟩

private noncomputable def sup_convolution_kernel (w : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨆ y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (w y - k * dist x y)

section Bounded

variable {w : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w y ≤ M)
  {k : ℝ} (hk : 0 ≤ k)
include hM hk

private theorem sup_convolution_bdd_above (x : EuclideanSpace ℝ (Fin d)) :
    BddAbove (range fun y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 => w y - k * dist x y) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨y, rfl⟩
  have := hM y y.2
  nlinarith [dist_nonneg (x := x) (y := (y : EuclideanSpace ℝ (Fin d)))]

private theorem pointwise_le_sup_inf {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall 0 1) :
    w x ≤ sup_convolution_kernel w k x := by
  have := le_ciSup (sup_convolution_bdd_above hM hk x) ⟨x, hx⟩
  simpa [sup_convolution_kernel] using this

private theorem sup_convolution_le_bound (x : EuclideanSpace ℝ (Fin d)) : sup_convolution_kernel w k x ≤ M :=
  ciSup_le fun y => by
    have := hM y y.2
    nlinarith [dist_nonneg (x := x) (y := (y : EuclideanSpace ℝ (Fin d)))]

private theorem sup_convolution_lipschitz :
    LipschitzWith k.toNNReal (sup_convolution_kernel w k) := by
  refine LipschitzWith.of_le_add_mul' k fun x x' => ?_
  unfold sup_convolution_kernel
  refine ciSup_le fun y => ?_
  have h1 := le_ciSup (sup_convolution_bdd_above hM hk x') y
  have h2 := mul_le_mul_of_nonneg_left (dist_triangle x' x (y : EuclideanSpace ℝ (Fin d))) hk
  rw [dist_comm x' x] at h2
  linarith

end Bounded

theorem integral_lower_bound_via_polynomials (w : EuclideanSpace ℝ (Fin d) → ℝ) {b c : ℝ}
    (hw : UpperSemicontinuousOn w (closedBall 0 1)) (hb : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, b ≤ w y)
    (hP : ∀ P : MvPolynomial (Fin d) ℝ, (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w y ≤ eval (fun i => y i) P) →
      c ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, eval (fun i => y i) P) :
    c ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) 1, w y := by
  obtain ⟨M, hM⟩ := hw.bddAbove_of_isCompact (isCompact_closedBall 0 1)
  have hM' : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w y ≤ M := fun y hy => hM ⟨y, hy, rfl⟩
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => by positivity
  have hP' : ∀ k : ℕ, ∃ P : MvPolynomial (Fin d) ℝ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      |eval (fun i => x i) P - (sup_convolution_kernel w k x + 1 / (k + 1))| < 1 / (k + 1) := fun k =>
    stone_weierstrass_approximation_2 ⟨fun x => sup_convolution_kernel w k x + 1 / (k + 1),
      ((sup_convolution_lipschitz hM' k.cast_nonneg).continuous.add continuous_const)⟩ (hpos k)
  choose P h_degree_bound_18 using hP'
  have h_covering_5 : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, w x ≤ eval (fun i => x i) (P k) := by
    intro k x hx
    have h1 := pointwise_le_sup_inf hM' k.cast_nonneg hx
    have h2 := (abs_lt.1 (h_degree_bound_18 k x hx)).1
    linarith
  have hbelow : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      eval (fun i => x i) (P k) ≤ sup_convolution_kernel w k x + 2 / (k + 1) := by
    intro k x hx
    have h2 := (abs_lt.1 (h_degree_bound_18 k x hx)).2
    have : (2 : ℝ) / (k + 1) = 1 / (k + 1) + 1 / (k + 1) := by ring
    linarith
  have hlim : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      Tendsto (fun k => eval (fun i => x i) (P k)) atTop (𝓝 (w x)) := by
    intro x hx
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k => lt_of_lt_of_le ha (h_covering_5 k x hx),
      fun a ha => ?_⟩
    set ε := (a - w x) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨δ, hδ, pair_component_2⟩ := Metric.mem_nhdsWithin_iff.1 (hw x hx (w x + ε) (by linarith))
    obtain ⟨N, hN⟩ := exists_nat_gt (max ((M - w x) / δ) (2 / ε))
    filter_upwards [eventually_ge_atTop N] with k hk
    have transition_bound : (N : ℝ) ≤ k := by exact_mod_cast hk
    have from_membership : (M - w x) / δ < k := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hN) transition_bound
    have transfer_prop_a : 2 / ε < k := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN) transition_bound
    have hsup : sup_convolution_kernel w k x ≤ w x + ε := by
      refine ciSup_le fun y => ?_
      by_cases hy : dist (y : EuclideanSpace ℝ (Fin d)) x < δ
      · have : w y < w x + ε := pair_component_2 ⟨mem_ball.2 hy, y.2⟩
        have : 0 ≤ (k : ℝ) * dist x y := by positivity
        linarith
      · push Not at hy
        have y_is_n_smul_x := hM' y y.2
        have h3 : M - w x < k * δ := by rwa [div_lt_iff₀ hδ] at from_membership
        rw [dist_comm] at hy
        have : (k : ℝ) * δ ≤ k * dist x y := mul_le_mul_of_nonneg_left hy k.cast_nonneg
        linarith
    have h2 : 2 / ((k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε0] at transfer_prop_a
      linarith
    have := hbelow k x hx
    linarith
  set C := |b| + |M| + 2 with hC
  have hbound : ∀ k, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, |eval (fun i => x i) (P k)| ≤ C := by
    intro k x hx
    have h1 := h_covering_5 k x hx
    have h2 := hbelow k x hx
    have h3 := sup_convolution_le_bound hM' (k := (k : ℝ)) k.cast_nonneg x
    have h4 := hb x hx
    have h5 : 2 / ((k : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    rw [abs_le]; constructor <;> [nlinarith [neg_abs_le b, le_abs_self M, abs_nonneg M];
      nlinarith [le_abs_self M, abs_nonneg b]]
  have hcont : ∀ k, Continuous fun x : EuclideanSpace ℝ (Fin d) => eval (fun i => x i) (P k) := by
    intro k
    have : (fun x : EuclideanSpace ℝ (Fin d) => eval (fun i => x i) (P k)) = fun x => aeval embed_option_sigma (P k) x := by
      ext x; rw [aeval_equals_eval_stone_weierstrass_approximation]
    rw [this]; exact (aeval embed_option_sigma (P k)).continuous
  have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  have hae : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) 1)),
      Tendsto (fun k => eval (fun i => x i) (P k)) atTop (𝓝 (w x)) :=
    ae_restrict_of_forall_mem measurableSet_ball fun x hx => hlim x (ball_subset_closedBall hx)
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun k => (hcont k).aestronglyMeasurable) (integrable_const C)
    (fun k => ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
      simpa [Real.norm_eq_abs] using hbound k x (ball_subset_closedBall hx)) hae
  exact ge_of_tendsto' hconv fun k => hP (P k) (h_covering_5 k)

end bounded_height_framework_2.main_multivariable_approximation.harmonic_polynomial_approx.stone_weierstrass_approximation

import Proofs.viscosity_solution_equiv
import Proofs.complex_norm_approximation
import Proofs.ball_rotation_integral_mean_value

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation

open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.weighted_integral_bounds bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.smooth_cutoff_construction
  bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.approximation_norm_bounds bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.ball_rotation_mean_value
  bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.quadratic_defect_estimates

private lemma exp_power_inequality_main_multivariable_approximation {k l t : ℝ} (hk : 0 < k) (hl : 0 < l) (ht : 0 ≤ t) :
    (1 + t) ^ k ≤ (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (l / 16 * t) := by
  set a := min 1 (l / (16 * k))
  have ha : 0 < a := lt_min one_pos (by positivity)
  have imaginary_part_inequality : a ≤ 1 := min_le_left _ _
  have hak : a * k ≤ l / 16 := by
    have : a ≤ l / (16 * k) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h1 : 1 + t ≤ a⁻¹ * Real.exp (a * t) := by
    have := Real.add_one_le_exp (a * t)
    rw [le_inv_mul_iff₀ ha]
    nlinarith
  calc (1 + t) ^ k ≤ (a⁻¹ * Real.exp (a * t)) ^ k := Real.rpow_le_rpow (by positivity) h1 hk.le
    _ = a⁻¹ ^ k * Real.exp (a * t * k) := by
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    _ ≤ a⁻¹ ^ k * Real.exp (l / 16 * t) := by
        have := mul_le_mul_of_nonneg_right hak ht
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

private lemma ball_exp_bound {n : ℕ} {k l ε : ℝ} (hk : 0 < k) (hl : 0 < l) (hε0 : 0 < ε) (hε : ε ≤ 1) {y z : complex_vector_main_multivariable_approximation n}
    (hz : z ∈ ball y 1) :
    Real.exp (-(l / 4 * squared_norm_sum_main_multivariable_approximation z)) * (squared_norm_sum_main_multivariable_approximation z + ε ^ 2) ^ k ≤
      (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8) * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by
  set t := squared_norm_sum_main_multivariable_approximation z
  have ht : 0 ≤ t := cone_squared_norm_nonnegativity z
  have hzt := norm_sq_le_quadratic_form_cone_bound_implication_chain z
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have h1 : (t + ε ^ 2) ^ k ≤ (1 + t) ^ k := Real.rpow_le_rpow (by positivity) (by linarith) hk.le
  have h2 := exp_power_inequality_main_multivariable_approximation hk hl ht
  have hd : ‖y‖ - 1 ≤ ‖z‖ := by
    have := abs_norm_sub_norm_le y z
    have hz' : ‖y - z‖ < 1 := by rw [← dist_eq_norm, dist_comm]; exact hz
    linarith [(abs_le.1 this).2]
  have hs : l / 8 * ‖y‖ ^ 2 - 3 * l / 8 ≤ 3 * l / 16 * t := by
    have hzs : 3 * l / 16 * ‖z‖ ^ 2 ≤ 3 * l / 16 * t := by nlinarith
    by_cases hr : 1 ≤ ‖y‖
    · have : (‖y‖ - 1) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by linarith) hd 2
      nlinarith [sq_nonneg (‖y‖ - 3)]
    · have hy1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
      nlinarith [mul_le_mul_of_nonneg_left hy1 hl.le]
  calc Real.exp (-(l / 4 * t)) * (t + ε ^ 2) ^ k
      ≤ Real.exp (-(l / 4 * t)) * ((min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (l / 16 * t)) := by
        gcongr
        exact h1.trans h2
    _ = (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (-(3 * l / 16 * t)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
    _ ≤ (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8 + -(l / 8) * ‖y‖ ^ 2) := by
        gcongr
        linarith
    _ = _ := by rw [Real.exp_add]; ring


private lemma norm_ratio_taylor_bound {n : ℕ} {l c k ε : ℝ} {v : complex_vector_main_multivariable_approximation n → ℝ} {g h : complex_vector_main_multivariable_approximation n → ℂ} {y z : complex_vector_main_multivariable_approximation n}
    (hk : 0 < k) (hl : 0 < l) (hε0 : 0 < ε) (epsilon_minus_one_mem : ε ≤ 1) (hz : z ∈ ball y 1)
    (hgb : ‖g z‖ ^ 2 * Real.exp (-v z) ≤ Real.exp c) (h_cond : 1 / 4 ≤ squared_norm_sum_main_multivariable_approximation z → g z = 0) :
    ‖h z‖ ^ 2 * Real.exp (-v z) ≤ 2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) +
      2 * ((min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8)) * Real.exp (-(l / 8) * ‖y‖ ^ 2) *
        (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * squared_norm_sum_main_multivariable_approximation z + k * Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2)))) := by
  set D := (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8)
  have hsq : ‖h z‖ ^ 2 ≤ 2 * ‖g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2 := by
    have : ‖h z‖ ≤ ‖g z‖ + ‖g z - h z‖ := by
      calc ‖h z‖ = ‖g z - (g z - h z)‖ := by congr 1; ring
        _ ≤ ‖g z‖ + ‖g z - h z‖ := norm_sub_le _ _
    calc ‖h z‖ ^ 2 ≤ (‖g z‖ + ‖g z - h z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      _ ≤ 2 * ‖g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2 := by nlinarith [sq_nonneg (‖g z‖ - ‖g z - h z‖)]
  have hg1 : ‖g z‖ ^ 2 * Real.exp (-v z) ≤ Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by
    by_cases h_gz_zero : g z = 0
    · rw [h_gz_zero, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · have hN : squared_norm_sum_main_multivariable_approximation z < 1 / 4 := by
        by_contra hN
        exact h_gz_zero (h_cond (le_of_not_gt hN))
      have h_z_eq_neg_sum : ‖z‖ ^ 2 < 1 / 4 := (norm_sq_le_quadratic_form_cone_bound_implication_chain z).trans_lt hN
      have coordinate_satisfies_H : ‖z‖ < 1 / 2 := by nlinarith [norm_nonneg z]
      have hyz : ‖y‖ < 3 / 2 := by
        have := abs_norm_sub_norm_le y z
        have hz' : ‖y - z‖ < 1 := by rw [← dist_eq_norm, dist_comm]; exact hz
        linarith [(abs_le.1 this).2]
      have const_fn_bound : 1 ≤ Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by
        rw [← Real.exp_add]
        have h_y_in_ball : ‖y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg y]
        exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left h_y_in_ball hl.le])
      calc ‖g z‖ ^ 2 * Real.exp (-v z) ≤ Real.exp c := hgb
        _ = Real.exp c * 1 := (mul_one _).symm
        _ ≤ Real.exp c * (Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left const_fn_bound (Real.exp_pos _).le
        _ = Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by ring
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation z + ε ^ 2 := add_pos_of_nonneg_of_pos (cone_squared_norm_nonnegativity z) (pow_pos hε0 2)
  have hsplit : Real.exp (-v z) = Real.exp (-(v z - l / 4 * squared_norm_sum_main_multivariable_approximation z + k * Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2))) *
      (Real.exp (-(l / 4 * squared_norm_sum_main_multivariable_approximation z)) * (squared_norm_sum_main_multivariable_approximation z + ε ^ 2) ^ k) := by
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h_frobenius_defect_eq := ball_exp_bound hk hl hε0 epsilon_minus_one_mem hz
  have hg2 : ‖g z - h z‖ ^ 2 * Real.exp (-v z) ≤
      D * Real.exp (-(l / 8) * ‖y‖ ^ 2) * (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * squared_norm_sum_main_multivariable_approximation z + k * Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2)))) := by
    rw [hsplit]
    have hq : 0 ≤ ‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * squared_norm_sum_main_multivariable_approximation z + k * Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2))) := by
      positivity
    calc ‖g z - h z‖ ^ 2 * (Real.exp (-(v z - l / 4 * squared_norm_sum_main_multivariable_approximation z + k * Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2))) *
          (Real.exp (-(l / 4 * squared_norm_sum_main_multivariable_approximation z)) * (squared_norm_sum_main_multivariable_approximation z + ε ^ 2) ^ k))
        = (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * squared_norm_sum_main_multivariable_approximation z + k * Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2)))) *
          (Real.exp (-(l / 4 * squared_norm_sum_main_multivariable_approximation z)) * (squared_norm_sum_main_multivariable_approximation z + ε ^ 2) ^ k) := by ring
      _ ≤ (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * squared_norm_sum_main_multivariable_approximation z + k * Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2)))) *
          (D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left h_frobenius_defect_eq hq
      _ = _ := by ring
  have h_norm_bound_18 : ‖h z‖ ^ 2 * Real.exp (-v z) ≤ 2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) +
      2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2) * (‖g z - h z‖ ^ 2 * Real.exp (-(v z - l / 4 * squared_norm_sum_main_multivariable_approximation z + k * Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2)))) := by
    have he := Real.exp_pos (-v z)
    have : ‖h z‖ ^ 2 * Real.exp (-v z) ≤ 2 * (‖g z‖ ^ 2 * Real.exp (-v z)) + 2 * (‖g z - h z‖ ^ 2 * Real.exp (-v z)) := by
      calc ‖h z‖ ^ 2 * Real.exp (-v z)
          ≤ (2 * ‖g z‖ ^ 2 + 2 * ‖g z - h z‖ ^ 2) * Real.exp (-v z) :=
            mul_le_mul_of_nonneg_right hsq he.le
        _ = _ := by ring
    linarith
  exact h_norm_bound_18

theorem main_implication_chain_g : smooth_approximation_tools := by
  intro hL hH hP h_extra_20 h_intro_28 hS n l Λ hn hl
  obtain ⟨log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds, hCS⟩ := hS n
  obtain ⟨K, hK0, hK⟩ := fderiv_cutoff_bounded (n := n)
  set c : ℝ := |log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds| * |Λ|
  have hc : 0 ≤ c := by positivity
  set A : ℝ := Real.exp c * (c / 2 + K) ^ 2
  have hA : 0 ≤ A := by positivity
  set M : ENNReal := integral_bound_constant n l A
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have m_ne_top : M ≠ ⊤ := by
    simp only [M, integral_bound_constant]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨?_,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne⟩)
    exact (bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.dimension_and_integral_finiteness.integral_neg_power_finite (n := n)
      (by linarith) (by linarith)).ne
  have two_dvd_m : 2 * M ≠ ⊤ := ENNReal.mul_ne_top (by simp) m_ne_top
  set V : ℝ := volume.real (ball (0 : complex_vector_main_multivariable_approximation n) 1)
  have hV : 0 < V := by
    simp only [V, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set k : ℝ := (n : ℝ) + 1 / 2
  have hk : 0 < k := by positivity
  set D : ℝ := (min 1 (l / (16 * k)))⁻¹ ^ k * Real.exp (3 * l / 8)
  have hD : 0 ≤ D := by positivity
  set E : ℝ := Real.exp (|Λ| * n)
  have hE : 0 < E := Real.exp_pos _
  set σ2 : ℝ := 4 * E / V
  have hσ2 : 0 < σ2 := by positivity
  set B : ℝ := 2 * Real.exp c * Real.exp (l / 2) * V + 2 * D * (2 * M).toReal
  have hB : 0 ≤ B := by positivity
  refine ⟨σ2 * (E / V) * B, ?_⟩
  intro R hR v fatou_component h_main_hypothesis_2
  have hax : squared_norm_sum_main_multivariable_approximation (pigeonhole_large_coordinate (⟨0, hn⟩ : Fin n)) = 1 := by
    unfold squared_norm_sum_main_multivariable_approximation pigeonhole_large_coordinate
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n) (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hΛ : l ≤ Λ := by
    have h0 := h_main_hypothesis_2 0 (mem_ball_self (by linarith)) (pigeonhole_large_coordinate ⟨0, hn⟩)
    rw [hax] at h0
    linarith [h0.1, h0.2]
  have h_norm_nonzero : 0 < Λ := hl.trans_le hΛ
  have h_abs_lambda_eq : |Λ| = Λ := abs_of_pos h_norm_nonzero
  have valuation_compat_expansion : ball (0 : complex_vector_main_multivariable_approximation n) 3 ⊆ ball 0 R := ball_subset_ball hR
  obtain ⟨P, hPc, hPb⟩ := hCS v Λ (fatou_component.mono valuation_compat_expansion) fun y hy u => abs_le.2
    ⟨by have := (h_main_hypothesis_2 y (valuation_compat_expansion hy) u).1; nlinarith [cone_squared_norm_nonnegativity u], (h_main_hypothesis_2 y (valuation_compat_expansion hy) u).2⟩
  have h_matrix_identity : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1, |(P y).re - v y| ≤ c * ‖y‖ ^ 2 ∧
      ∀ u, ‖complex_holomorphic_derivative P y u‖ ≤ c * ‖y‖ * ‖u‖ := by
    intro y hy
    obtain ⟨h1, h2⟩ := hPb y hy
    have h_divisibility_2 : log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds * Λ ≤ c := by
      simp only [c, h_abs_lambda_eq]
      exact mul_le_mul_of_nonneg_right (le_abs_self log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds) h_norm_nonzero.le
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right h_divisibility_2 (sq_nonneg _)), fun u => (h2 u).trans ?_⟩
    have := mul_nonneg (norm_nonneg y) (norm_nonneg u)
    calc log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds * Λ * ‖y‖ * ‖u‖ = log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds * Λ * (‖y‖ * ‖u‖) := by ring
      _ ≤ c * (‖y‖ * ‖u‖) := mul_le_mul_of_nonneg_right h_divisibility_2     this
      _ = c * ‖y‖ * ‖u‖ := by ring
  obtain ⟨main_theorem_assembly_3, hgb, h_cond, hg0⟩ := gaussian_weighted_cutoff_main_estimate hPc hc hK0 hK h_matrix_identity
  set g := gaussian_weighted_cutoff P
  have alg_elem_in_bot_over_alg_closed : ContDiff ℝ ∞ g := gaussian_weighted_cutoff_smooth hPc
  have hex : ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ h : complex_vector_main_multivariable_approximation n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      top_val (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * squared_norm_sum_main_multivariable_approximation y + ((n : ℝ) + 1 / 2) * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2)) ≤ 2 * M :=
    fun ε hε => approximation_existence_bound_weighted_integral_bounds hL hP h_intro_28 hl (by linarith) hA hε.1 fatou_component
      (fun y hy u => (h_main_hypothesis_2 y hy u).1) alg_elem_in_bot_over_alg_closed.contDiffOn (fun y _ j => main_theorem_assembly_3 y j)
  have gcd_ne_zero : g 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hg0
    simp at hg0
  obtain ⟨ε, hε, h, hh, top_val_eq, h0⟩ := approximation_with_norm_bound_approximation_norm_bounds hH hn (by linarith : (1 : ℝ) < R) hl.le
    (fatou_component.continuousOn.continuousAt (ball_mem_nhds 0 (by linarith))) alg_elem_in_bot_over_alg_closed.continuous.continuousAt gcd_ne_zero two_dvd_m hex
  have term_dvqduu : ContinuousOn h (ball 0 R) := hh.continuousOn
  have hvc : ContinuousOn v (ball 0 R) := fatou_component.continuousOn
  have hsub : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) (R - 1), closedBall y 1 ⊆ ball (0 : complex_vector_main_multivariable_approximation n) R := by
    intro y hy z hz
    rw [mem_ball_zero_iff] at hy ⊢
    rw [mem_closedBall, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
      _ < R := by linarith
  set f : complex_vector_main_multivariable_approximation n → ℝ := fun z => ‖h z‖ ^ 2 * Real.exp (-v z)
  have rational_in_zmultiples_implies_zero : ∀ z, 0 ≤ f z := fun z => by simp only [f]; positivity
  have hfc : ContinuousOn f (ball 0 R) :=
    (term_dvqduu.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hvc.neg)
  have hfi : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) (R - 1), IntegrableOn f (ball y 1) := fun y hy =>
    ((hfc.mono (hsub y hy)).integrableOn_compact (isCompact_closedBall y 1)).mono_set ball_subset_closedBall
  have h_sieve_weight : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) (R - 1), f y * V ≤ E * ∫ z in ball y 1, f z := by
    intro y hy
    have hW := main_estimate_with_exponential_weight hL hH hP isOpen_ball hh fatou_component (fun x hx u => (h_main_hypothesis_2 x hx u).2) y
    have w_continuous_on : ContinuousOn (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * squared_norm_sum_main_multivariable_approximation (z - y))) (closedBall y 1) :=
      ((term_dvqduu.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn (hvc.neg.add (continuousOn_const.mul
        ((norm_sq_smooth (n := n)).continuous.comp (continuous_id.sub continuous_const)).continuousOn)))).mono
        (hsub y hy)
    have h1 := mean_value_inequality_ball_ball_rotation_mean_value one_pos hW w_continuous_on (hsub y hy)
    have cont_diff_at : ‖h y‖ ^ 2 * Real.exp (-v y + Λ * squared_norm_sum_main_multivariable_approximation (y - y)) = f y := by
      simp [f, squared_norm_sum_main_multivariable_approximation]
    rw [cont_diff_at] at h1
    refine h1.trans ?_
    have h_surj_6 : IntegrableOn (fun z => ‖h z‖ ^ 2 * Real.exp (-v z + Λ * squared_norm_sum_main_multivariable_approximation (z - y))) (ball y 1) :=
      (w_continuous_on.integrableOn_compact (isCompact_closedBall y 1)).mono_set ball_subset_closedBall
    rw [← integral_const_mul]
    refine setIntegral_mono_on h_surj_6 ((hfi y hy).const_mul E) measurableSet_ball fun z hz => ?_
    have hd : squared_norm_sum_main_multivariable_approximation (z - y) ≤ n := by
      have := quadratic_form_le_card_norm_sq (z - y)
      have hz' : ‖z - y‖ < 1 := by rw [← dist_eq_norm]; exact hz
      have : ‖z - y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - y)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have he : Real.exp (Λ * squared_norm_sum_main_multivariable_approximation (z - y)) ≤ E := by
      simp only [E, h_abs_lambda_eq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hd h_norm_nonzero.le)
    simp only [f]
    rw [Real.exp_add]
    calc ‖h z‖ ^ 2 * (Real.exp (-v z) * Real.exp (Λ * squared_norm_sum_main_multivariable_approximation (z - y)))
        = (‖h z‖ ^ 2 * Real.exp (-v z)) * Real.exp (Λ * squared_norm_sum_main_multivariable_approximation (z - y)) := by ring
      _ ≤ (‖h z‖ ^ 2 * Real.exp (-v z)) * E := mul_le_mul_of_nonneg_left he (by positivity)
      _ = E * (‖h z‖ ^ 2 * Real.exp (-v z)) := by ring
  have h_ball_prop : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) (R - 1),
      ∫ z in ball y 1, f z = (∫⁻ z in ball y 1, ENNReal.ofReal (f z)).toReal := fun y hy =>
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall rational_in_zmultiples_implies_zero) (hfi y hy).aestronglyMeasurable
  have zero_in_ball_3 : (0 : complex_vector_main_multivariable_approximation n) ∈ ball (0 : complex_vector_main_multivariable_approximation n) (R - 1) := mem_ball_self (by linarith)
  have hfz : 1 / 4 ≤ f 0 := by
    have h4 : ‖g 0‖ ^ 2 ≤ 4 * ‖h 0‖ ^ 2 := by nlinarith [norm_nonneg (g 0)]
    have he := Real.exp_pos (-v 0)
    simp only [f]
    nlinarith
  have ideal_restriction_norm_bound : V / (4 * E) ≤ (∫⁻ z in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal (f z)).toReal := by
    have h1 := h_sieve_weight 0 zero_in_ball_3
    rw [h_ball_prop 0 zero_in_ball_3] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set σ := Real.sqrt σ2
  have hσ : σ ^ 2 = σ2 := Real.sq_sqrt hσ2.le
  have homogeneous_scaling_identity : ∀ z, ‖(σ : ℂ) * h z‖ ^ 2 * Real.exp (-v z) = σ2 * f z := fun z => by
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hσ]
    ring
  refine ⟨fun z => (σ : ℂ) * h z, hh.const_mul _, ?_, ?_⟩
  · unfold top_val
    simp_rw [homogeneous_scaling_identity]
    rw [show (fun z => ENNReal.ofReal (σ2 * f z)) = fun z => ENNReal.ofReal σ2 * ENNReal.ofReal (f z) from
      funext fun z => ENNReal.ofReal_mul hσ2.le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    set X := ∫⁻ z in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal (f z)
    by_cases hX : X = ⊤
    · rw [hX, ENNReal.mul_top (by simpa using hσ2)]
      exact le_top
    · rw [← ENNReal.ofReal_toReal hX, ← ENNReal.ofReal_mul hσ2.le, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (1 : ℝ) = σ2 * (V / (4 * E)) := by simp only [σ2]; field_simp
        _ ≤ σ2 * X.toReal := mul_le_mul_of_nonneg_left ideal_restriction_norm_bound hσ2.le
  · intro y hy
    rw [homogeneous_scaling_identity]
    have existence_special_eigenvector : ∀ z ∈ ball y 1, ENNReal.ofReal (f z) ≤ ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2)) +
        ENNReal.ofReal (2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * ENNReal.ofReal (‖g z - h z‖ ^ 2 *
          Real.exp (-(v z - l / 4 * squared_norm_sum_main_multivariable_approximation z + k * Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2)))) := by
      intro z hz
      have h_norm_bound_18 := norm_ratio_taylor_bound (h := h) hk hl hε.1 hε.2 hz (hgb z) (h_cond z)
      calc ENNReal.ofReal (f z) ≤ ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2) +
            2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2) * (‖g z - h z‖ ^ 2 *
              Real.exp (-(v z - l / 4 * squared_norm_sum_main_multivariable_approximation z + k * Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2))))) := ENNReal.ofReal_le_ofReal h_norm_bound_18
        _ ≤ _ := by
          refine ENNReal.ofReal_add_le.trans (le_of_eq ?_)
          congr 1
          exact ENNReal.ofReal_mul (by positivity)
    have hvol : volume (ball y (1 : ℝ)) = ENNReal.ofReal V := by
      rw [Measure.addHaar_ball_center]
      simp only [V, Measure.real]
      rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    have left_kernel_of_one_minus_eps : (∫⁻ z in ball y 1, ENNReal.ofReal (f z)) ≤ ENNReal.ofReal (B * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := by
      calc (∫⁻ z in ball y 1, ENNReal.ofReal (f z))
          ≤ ∫⁻ z in ball y 1, (ENNReal.ofReal (2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * ENNReal.ofReal (‖g z - h z‖ ^ 2 *
              Real.exp (-(v z - l / 4 * squared_norm_sum_main_multivariable_approximation z + k * Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2)))) +
              ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2))) :=
            setLIntegral_mono' measurableSet_ball fun z hz => (existence_special_eigenvector z hz).trans (le_of_eq (add_comm _ _))
        _ = ENNReal.ofReal (2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * (∫⁻ z in ball y 1, ENNReal.ofReal (‖g z - h z‖ ^ 2 *
              Real.exp (-(v z - l / 4 * squared_norm_sum_main_multivariable_approximation z + k * Real.log (squared_norm_sum_main_multivariable_approximation z + ε ^ 2))))) +
              ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * volume (ball y (1 : ℝ)) := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              setLIntegral_const]
        _ ≤ ENNReal.ofReal (2 * D * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * (2 * M) +
              ENNReal.ofReal (2 * Real.exp c * Real.exp (l / 2) * Real.exp (-(l / 8) * ‖y‖ ^ 2)) * ENNReal.ofReal V := by
            rw [hvol]
            gcongr
            exact (lintegral_mono_set (ball_subset_closedBall.trans (hsub y hy))).trans top_val_eq
        _ = ENNReal.ofReal (B * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := by
            rw [← ENNReal.ofReal_toReal two_dvd_m, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            simp only [B]
            ring
    have hJ' := ENNReal.toReal_le_of_le_ofReal (by positivity) left_kernel_of_one_minus_eps
    have h1 := h_sieve_weight y hy
    rw [h_ball_prop y hy] at h1
    have hfy : f y ≤ E / V * (B * Real.exp (-(l / 8) * ‖y‖ ^ 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hV]
      nlinarith
    calc σ2 * f y ≤ σ2 * (E / V * (B * Real.exp (-(l / 8) * ‖y‖ ^ 2))) := mul_le_mul_of_nonneg_left hfy hσ2.le
      _ = σ2 * (E / V) * B * Real.exp (-(l / 8) * ‖y‖ ^ 2) := by ring

end bounded_height_framework.main_multivariable_approximation

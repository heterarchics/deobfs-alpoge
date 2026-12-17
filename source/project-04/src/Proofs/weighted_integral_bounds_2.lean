import Proofs.quadratic_defect_estimates
import Proofs.norm_squared_derivatives
import Proofs.complex_norm_finiteness

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.weighted_integral_bounds

open bounded_height_framework.main_multivariable_approximation bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.second_derivative_properties
  bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.quadratic_defect_estimates

variable {n : ℕ}

def truncated_weight_function_weighted_integral_bounds (A : ℝ) (y : complex_vector_main_multivariable_approximation n) : ℝ := if squared_norm_sum_main_multivariable_approximation y < 1 / 16 then A * squared_norm_sum_main_multivariable_approximation y else if squared_norm_sum_main_multivariable_approximation y < 1 then A else 0

theorem cone_squared_norm_nonnegativity (y : complex_vector_main_multivariable_approximation n) : 0 ≤ squared_norm_sum_main_multivariable_approximation y := Finset.sum_nonneg fun i _ => by positivity

theorem norm_sq_le_quadratic_form_cone_bound_implication_chain (y : complex_vector_main_multivariable_approximation n) : ‖y‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation y := by
  have h : ‖y‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = squared_norm_sum_main_multivariable_approximation y := Real.sq_sqrt (cone_squared_norm_nonnegativity y)

def integral_bound_constant (n : ℕ) (l A : ℝ) : ENNReal :=
  ENNReal.ofReal (4 / l * n * Real.exp (l / 4) * A) *
    ((∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation y ^ (-((n : ℝ) - 1 / 2)))) +
      ENNReal.ofReal (16 ^ ((n : ℝ) + 1 / 2)) * volume (ball (0 : complex_vector_main_multivariable_approximation n) 1))


theorem weighted_power_inequality_weighted_integral_bounds {t : ℝ} (ht : 0 ≤ t) (ε : ℝ) :
    t * (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t ^ (-((n : ℝ) - 1 / 2)) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact Real.rpow_nonneg le_rfl _
  · have h1 : (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t ^ (-((n : ℝ) + 1 / 2)) :=
      Real.rpow_le_rpow_of_nonpos h (by nlinarith) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    calc t * (t + ε ^ 2) ^ (-((n : ℝ) + 1 / 2)) ≤ t * t ^ (-((n : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left h1 ht
      _ = t ^ (-((n : ℝ) - 1 / 2)) := by
          rw [show -((n : ℝ) - 1 / 2) = 1 + -((n : ℝ) + 1 / 2) by ring, Real.rpow_add h, Real.rpow_one]

theorem weighted_integral_bound_weighted_integral_bounds {l A ε : ℝ} (hl : 0 < l) (hA : 0 ≤ A) (hε : 0 < ε) {Ω : Set (complex_vector_main_multivariable_approximation n)}
    (sym_implies : MeasurableSet Ω) {F v : complex_vector_main_multivariable_approximation n → ℝ}
    (hF : ∀ y ∈ Ω, F y * Real.exp (-v y) ≤ 4 / l * n * truncated_weight_function_weighted_integral_bounds A y) :
    top_val Ω F (fun y => v y - l / 4 * squared_norm_sum_main_multivariable_approximation y + ((n : ℝ) + 1 / 2) * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2)) ≤
      integral_bound_constant n l A := by
  set k : ℝ := (n : ℝ) + 1 / 2
  set c₀ : ℝ := 4 / l * n * Real.exp (l / 4) * A
  have hc₀ : 0 ≤ c₀ := by positivity
  have existence_special_eigenvector : ∀ y ∈ Ω, ENNReal.ofReal (F y * Real.exp (-(v y - l / 4 * squared_norm_sum_main_multivariable_approximation y + k * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2)))) ≤
      (ball (0 : complex_vector_main_multivariable_approximation n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * squared_norm_sum_main_multivariable_approximation y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y := by
    intro y hy
    have hN := cone_squared_norm_nonnegativity y
    have hpos : 0 < squared_norm_sum_main_multivariable_approximation y + ε ^ 2 := by positivity
    have hE : Real.exp (-(v y - l / 4 * squared_norm_sum_main_multivariable_approximation y + k * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2))) =
        Real.exp (-v y) * (Real.exp (l / 4 * squared_norm_sum_main_multivariable_approximation y) * (squared_norm_sum_main_multivariable_approximation y + ε ^ 2) ^ (-k)) := by
      rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hX : 0 ≤ Real.exp (l / 4 * squared_norm_sum_main_multivariable_approximation y) * (squared_norm_sum_main_multivariable_approximation y + ε ^ 2) ^ (-k) := by positivity
    have hFE : F y * Real.exp (-(v y - l / 4 * squared_norm_sum_main_multivariable_approximation y + k * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2))) ≤
        4 / l * n * truncated_weight_function_weighted_integral_bounds A y * (Real.exp (l / 4 * squared_norm_sum_main_multivariable_approximation y) * (squared_norm_sum_main_multivariable_approximation y + ε ^ 2) ^ (-k)) := by
      rw [hE, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hF y hy) hX
    by_cases h1 : squared_norm_sum_main_multivariable_approximation y < 1
    · have hy1 : y ∈ ball (0 : complex_vector_main_multivariable_approximation n) 1 := by
        rw [mem_ball_zero_iff]
        nlinarith [norm_sq_le_quadratic_form_cone_bound_implication_chain y, norm_nonneg y]
      rw [indicator_of_mem hy1]
      have exp_nilpotent_intertiner : Real.exp (l / 4 * squared_norm_sum_main_multivariable_approximation y) ≤ Real.exp (l / 4) := Real.exp_le_exp.2 (by nlinarith)
      by_cases h2 : squared_norm_sum_main_multivariable_approximation y < 1 / 16
      · refine le_add_right (ENNReal.ofReal_le_ofReal (hFE.trans ?_))
        simp only [truncated_weight_function_weighted_integral_bounds, h2, ↓reduceIte]
        have hm := weighted_power_inequality_weighted_integral_bounds (n := n) hN ε
        calc 4 / l * n * (A * squared_norm_sum_main_multivariable_approximation y) * (Real.exp (l / 4 * squared_norm_sum_main_multivariable_approximation y) * (squared_norm_sum_main_multivariable_approximation y + ε ^ 2) ^ (-k))
            = 4 / l * n * A * Real.exp (l / 4 * squared_norm_sum_main_multivariable_approximation y) * (squared_norm_sum_main_multivariable_approximation y * (squared_norm_sum_main_multivariable_approximation y + ε ^ 2) ^ (-k)) := by ring
          _ ≤ 4 / l * n * A * Real.exp (l / 4) * squared_norm_sum_main_multivariable_approximation y ^ (-((n : ℝ) - 1 / 2)) := by gcongr
          _ = c₀ * squared_norm_sum_main_multivariable_approximation y ^ (-((n : ℝ) - 1 / 2)) := by ring
      · refine le_add_left (ENNReal.ofReal_le_ofReal (hFE.trans ?_))
        simp only [truncated_weight_function_weighted_integral_bounds, h2, h1, ↓reduceIte]
        have pow_k_eq_16 : (squared_norm_sum_main_multivariable_approximation y + ε ^ 2) ^ (-k) ≤ 16 ^ k := by
          calc (squared_norm_sum_main_multivariable_approximation y + ε ^ 2) ^ (-k) ≤ (1 / 16 : ℝ) ^ (-k) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) (by nlinarith) (neg_nonpos.2 (by positivity))
            _ = 16 ^ k := by
                rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
        calc 4 / l * n * A * (Real.exp (l / 4 * squared_norm_sum_main_multivariable_approximation y) * (squared_norm_sum_main_multivariable_approximation y + ε ^ 2) ^ (-k))
            ≤ 4 / l * n * A * (Real.exp (l / 4) * 16 ^ k) := by gcongr
          _ = c₀ * 16 ^ k := by ring
    · have h0 : F y * Real.exp (-(v y - l / 4 * squared_norm_sum_main_multivariable_approximation y + k * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2))) ≤ 0 := by
        refine hFE.trans (le_of_eq ?_)
        have h2 : ¬ squared_norm_sum_main_multivariable_approximation y < 1 / 16 := fun h => h1 (h.trans (by norm_num))
        simp only [truncated_weight_function_weighted_integral_bounds, h1, h2, ↓reduceIte, mul_zero, zero_mul]
      rw [ENNReal.ofReal_of_nonpos h0]
      exact bot_le
  unfold top_val integral_bound_constant
  calc ∫⁻ y in Ω, ENNReal.ofReal (F y * Real.exp (-(v y - l / 4 * squared_norm_sum_main_multivariable_approximation y + k * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2))))
      ≤ ∫⁻ y in Ω, (ball (0 : complex_vector_main_multivariable_approximation n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * squared_norm_sum_main_multivariable_approximation y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y :=
        setLIntegral_mono' sym_implies existence_special_eigenvector
    _ ≤ ∫⁻ y, (ball (0 : complex_vector_main_multivariable_approximation n) 1).indicator
        (fun y => ENNReal.ofReal (c₀ * squared_norm_sum_main_multivariable_approximation y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) y :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1,
        (ENNReal.ofReal (c₀ * squared_norm_sum_main_multivariable_approximation y ^ (-((n : ℝ) - 1 / 2))) + ENNReal.ofReal (c₀ * 16 ^ k)) :=
        lintegral_indicator measurableSet_ball _
    _ = ENNReal.ofReal c₀ * ((∫⁻ y in ball (0 : complex_vector_main_multivariable_approximation n) 1, ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation y ^ (-((n : ℝ) - 1 / 2)))) +
        ENNReal.ofReal (16 ^ k) * volume (ball (0 : complex_vector_main_multivariable_approximation n) 1)) := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      simp only [ENNReal.ofReal_mul hc₀]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      ring

theorem approximation_existence_bound_weighted_integral_bounds (hL : second_derivative_axioms) (hP : equiv_two_solution_concepts) (h_intro_28 : weighted_approximation) {l R A ε : ℝ}
    (hl : 0 < l) (hR : 0 < R) (hA : 0 ≤ A) (hε : 0 < ε) {v : complex_vector_main_multivariable_approximation n → ℝ}
    (fatou_component : ContDiffOn ℝ ∞ v (ball 0 R)) (h_main_hypothesis_2 : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) R, ∀ u, l * squared_norm_sum_main_multivariable_approximation u ≤ complex_hessian_quadratic_form_main_multivariable_approximation v y u)
    {g : complex_vector_main_multivariable_approximation n → ℂ} (hg : ContDiffOn ℝ ∞ g (ball 0 R))
    (main_theorem_assembly_3 : ∀ y ∈ ball (0 : complex_vector_main_multivariable_approximation n) R, ∀ j, ‖complex_holomorphic_derivative g y (pigeonhole_large_coordinate j)‖ ^ 2 * Real.exp (-v y) ≤ truncated_weight_function_weighted_integral_bounds A y) :
    ∃ h : complex_vector_main_multivariable_approximation n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      top_val (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * squared_norm_sum_main_multivariable_approximation y + ((n : ℝ) + 1 / 2) * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2)) ≤
        2 * integral_bound_constant n l A := by
  set Ω : Set (complex_vector_main_multivariable_approximation n) := ball 0 R
  set k : ℝ := (n : ℝ) + 1 / 2
  set w : complex_vector_main_multivariable_approximation n → ℝ := fun y => v y + (-(l / 2)) * squared_norm_sum_main_multivariable_approximation y + k * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2)
  set φ : complex_vector_main_multivariable_approximation n → ℝ := fun y => l / 4 * squared_norm_sum_main_multivariable_approximation y
  set F : complex_vector_main_multivariable_approximation n → ℝ := fun y => 4 / l * ∑ j, ‖complex_holomorphic_derivative g y (pigeonhole_large_coordinate j)‖ ^ 2
  have h_is_open_2 : IsOpen Ω := isOpen_ball
  have log_smooth : ContDiff ℝ ∞ (fun y : complex_vector_main_multivariable_approximation n => Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2)) :=
    norm_sq_smooth.add contDiff_const |>.log fun y => by have := cone_squared_norm_nonnegativity y; positivity
  have hwc : ContDiffOn ℝ ∞ w Ω :=
    (fatou_component.add (contDiffOn_const.mul norm_sq_smooth.contDiffOn)).add (contDiffOn_const.mul log_smooth.contDiffOn)
  have hw : subharmonic_on_domain Ω w := by
    refine convex_on_open_set hP h_is_open_2 hwc fun y hy u => ?_
    have hvy : ContDiffAt ℝ 2 v y := (fatou_component.contDiffAt (h_is_open_2.mem_nhds hy)).of_le (by simp)
    have hn2 : ContDiffAt ℝ 2 (fun y : complex_vector_main_multivariable_approximation n => -(l / 2) * squared_norm_sum_main_multivariable_approximation y) y :=
      contDiffAt_const.mul (norm_sq_smooth.contDiffAt.of_le (by simp))
    have linear_le_tower : ContDiffAt ℝ 2 (fun y : complex_vector_main_multivariable_approximation n => k * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2)) y :=
      contDiffAt_const.mul (log_smooth.contDiffAt.of_le (by simp))
    have e1 := quadratic_defect_additive (f := fun y => v y + -(l / 2) * squared_norm_sum_main_multivariable_approximation y) (hvy.add hn2) linear_le_tower u
    have e2 := quadratic_defect_additive (f := v) hvy hn2 u
    have eval_rename_sum_inr_eq_aeval_map := lebesgue_measure_scalar_mult ((norm_sq_smooth (n := n)).contDiffAt (x := y) |>.of_le (by simp)) (-(l / 2)) u
    have bounded_rational_projection_with_lifting_main_implication_chains := lebesgue_measure_scalar_mult (log_smooth.contDiffAt (x := y) |>.of_le (by simp)) k u
    have main_implication_chain_main_implication_chains_2 := log_regularization_nonneg hL hε y u
    have nonzero_weight_existence_main_implication_chains_2 := (hL.2.2.2 n y u).1
    have hk : 0 ≤ k := by positivity
    simp only [w]
    rw [show (fun y => v y + -(l / 2) * squared_norm_sum_main_multivariable_approximation y + k * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2)) =
      (fun y => v y + -(l / 2) * squared_norm_sum_main_multivariable_approximation y) + (fun y => k * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2)) from rfl, e1,
      show (fun y => v y + -(l / 2) * squared_norm_sum_main_multivariable_approximation y) = v + (fun y => -(l / 2) * squared_norm_sum_main_multivariable_approximation y) from rfl, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains, nonzero_weight_existence_main_implication_chains_2]
    have := h_main_hypothesis_2 y hy u
    have hu := cone_squared_norm_nonnegativity u
    nlinarith [mul_nonneg hk main_implication_chain_main_implication_chains_2]
  have hD : valuation_bound_def Ω g F φ := by
    refine ⟨hg, contDiffOn_const.mul norm_sq_smooth.contDiffOn, ?_, fun y hy => ⟨?_, fun u => ⟨?_, ?_⟩⟩⟩
    · have hfd := hg.continuousOn_fderiv_of_isOpen h_is_open_2 (by simp)
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ?_)
      refine (ContinuousOn.norm ?_).pow 2
      unfold complex_holomorphic_derivative
      refine ((hfd.clm_apply continuousOn_const).add
        (continuousOn_const.mul (hfd.clm_apply continuousOn_const))).div_const 2
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
    · rw [lebesgue_measure_scalar_mult ((norm_sq_smooth (n := n)).contDiffAt.of_le (by simp)), (hL.2.2.2 n y u).1]
      exact mul_nonneg (by positivity) (cone_squared_norm_nonnegativity u)
    · have hdiff : DifferentiableAt ℝ g y :=
        (hg.contDiffAt (h_is_open_2.mem_nhds hy)).differentiableAt (by simp)
      rw [lebesgue_measure_scalar_mult ((norm_sq_smooth (n := n)).contDiffAt.of_le (by simp)), (hL.2.2.2 n y u).1]
      have := directional_derivative_cauchy_schwarz hdiff u
      calc ‖complex_holomorphic_derivative g y u‖ ^ 2 ≤ (∑ j, ‖complex_holomorphic_derivative g y (pigeonhole_large_coordinate j)‖ ^ 2) * squared_norm_sum_main_multivariable_approximation u := this
        _ = F y * (l / 4 * squared_norm_sum_main_multivariable_approximation u) := by simp only [F]; field_simp
  obtain ⟨h, hh, top_val_eq⟩ := h_intro_28 n Ω g F φ w (bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.norm_squared_derivatives.ball_is_open hL hR) hw hD
  refine ⟨h, hh, ?_⟩
  have h_w_def_3 : (w + φ) = fun y => v y - l / 4 * squared_norm_sum_main_multivariable_approximation y + k * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2) := by
    funext y
    simp only [Pi.add_apply, w, φ]
    ring
  rw [← h_w_def_3]
  refine top_val_eq.trans ?_
  gcongr
  rw [h_w_def_3]
  refine weighted_integral_bound_weighted_integral_bounds hl hA hε measurableSet_ball fun y hy => ?_
  calc F y * Real.exp (-v y) = 4 / l * ∑ j, ‖complex_holomorphic_derivative g y (pigeonhole_large_coordinate j)‖ ^ 2 * Real.exp (-v y) := by
        simp only [F]
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ 4 / l * ∑ _j : Fin n, truncated_weight_function_weighted_integral_bounds A y := by
        gcongr with j
        exact main_theorem_assembly_3 y hy j
    _ = 4 / l * n * truncated_weight_function_weighted_integral_bounds A y := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.weighted_integral_bounds

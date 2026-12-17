import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.gamma_log_expression
import Proofs.zeta_zero_sum_growth_bound
import Proofs.dirichlet_series_mangoldt
import Proofs.zeta_zero_summability
import Proofs.integral_arctan_zeta_bounds
import Proofs.zeta_zero_integral_bounds
import Proofs.core_log_gamma_bound
import Proofs.von_mangoldt_lseries_bounds

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

private lemma min_bound_by_integral_sum (T : ℝ) (hT : 1 ≤ T) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) ≤
      2 / Real.pi * (∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * ((2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2)) := by
  have h2 : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hρ]; ring
  have h1 : ‖ρ‖ = √(1 / 4 + ρ.im ^ 2) := by
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  rw [h2, h1]
  have hk := integral_lower_bound_zeta_zero_counting_bounds T (2 * T) ρ.im hT le_rfl
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : (9 / 4 + ρ.im ^ 2) ≠ 0 := by positivity
  have hd' : ((3 / 2) ^ 2 + ρ.im ^ 2 : ℝ) ≠ 0 := by positivity
  have e : 12 / (Real.pi * (9 / 4 + ρ.im ^ 2)) =
      8 / Real.pi * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
    field_simp; ring
  linarith

private lemma integral_upper_bound_zeta_zero_counting_bounds_3 (T γ : ℝ) (hT : 1 ≤ T) :
    (∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + γ ^ 2)) ≤ (2 * T - 1) * (1 / (1 + γ ^ 2)) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2 * T)
    (C := 1 / (1 + γ ^ 2)) (f := fun α : ℝ => 1 / (α ^ 2 + γ ^ 2)) (by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx1 : 1 < x := hx.1
      have hpos : 0 < x ^ 2 + γ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith)
  rw [abs_of_nonneg (by linarith)] at h
  calc (∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + γ ^ 2))
      ≤ ‖∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + γ ^ 2)‖ := Real.le_norm_self _
    _ ≤ 1 / (1 + γ ^ 2) * (2 * T - 1) := h
    _ = (2 * T - 1) * (1 / (1 + γ ^ 2)) := by ring

private lemma integral_nonneg_2 (T γ : ℝ) (hT : 1 ≤ T) :
    0 ≤ ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + γ ^ 2) :=
  intervalIntegral.integral_nonneg (by linarith) (fun u _ => by positivity)

private lemma cauchy_kernel_lower_bound (α γ : ℝ) (hα : 1 ≤ α) :
    α / (α ^ 2 + γ ^ 2) ≤ α * (1 / (1 + γ ^ 2)) := by
  rw [div_eq_mul_one_div]
  have : 0 < 1 + γ ^ 2 := by positivity
  gcongr
  nlinarith

private lemma weighted_sum_bound_via_integral (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Core.growth_bound_exp_one_half_power F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (T : ℝ) (hT : 1 ≤ T) :
    Core.sum_analytic_order_times_real_function F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) ≤
      2 / Real.pi * Core.sum_analytic_order_times_real_function F (fun ρ => ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * Core.sum_analytic_order_times_real_function F (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * Core.sum_analytic_order_times_real_function F (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2)) := by
  have hs := summable_analytic_order_times_inverse_imag_sq F hF hG hz
  have hw : ∀ ρ : {ρ : ℂ // F ρ = 0}, (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) :=
    fun ρ => Nat.cast_nonneg _
  have transition_matrix_existence : ∀ (β γ : ℝ), 0 < β → 0 ≤ β / (β ^ 2 + γ ^ 2) := fun β γ hβ => by positivity
  have h_proj_onto_lie : Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
      ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + (ρ : ℂ).im ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun ρ => mul_nonneg (hw ρ) (integral_nonneg_2 T _ hT))
      (fun ρ => ?_) (hs.mul_left (2 * T - 1))
    calc _ ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ((2 * T - 1) * (1 / (1 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left (integral_upper_bound_zeta_zero_counting_bounds_3 T _ hT) (hw ρ)
      _ = _ := by ring
  have extend_scalars_submodule_theta_series_lie_algebra : ∀ β : ℝ, 1 ≤ β → Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (β / (β ^ 2 + (ρ : ℂ).im ^ 2))) := by
    intro β hβ
    refine Summable.of_nonneg_of_le (fun ρ => mul_nonneg (hw ρ) (transition_matrix_existence β _ (by linarith)))
      (fun ρ => ?_) (hs.mul_left β)
    calc _ ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (β * (1 / (1 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left (cauchy_kernel_lower_bound β _ hβ) (hw ρ)
      _ = _ := by ring
  have s1 := extend_scalars_submodule_theta_series_lie_algebra (3 / 2) (by norm_num)
  have s2 := extend_scalars_submodule_theta_series_lie_algebra (2 * T) (by linarith)
  have h_combined := ((h_proj_onto_lie.mul_left (2 / Real.pi)).add (s1.mul_left (8 / Real.pi))).add
    (s2.mul_left (4 / Real.pi))
  have hle : ∀ ρ : {ρ : ℂ // F ρ = 0},
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2) ≤
        2 / Real.pi * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + (ρ : ℂ).im ^ 2)) +
          8 / Real.pi * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            ((3 / 2) / ((3 / 2) ^ 2 + (ρ : ℂ).im ^ 2))) +
          4 / Real.pi * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            ((2 * T) / ((2 * T) ^ 2 + (ρ : ℂ).im ^ 2))) := by
    intro ρ
    have h := min_bound_by_integral_sum T hT ρ (hz ρ ρ.2)
    calc _ ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          (2 / Real.pi * (∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + (ρ : ℂ).im ^ 2)) +
            8 / Real.pi * ((3 / 2) / ((3 / 2) ^ 2 + (ρ : ℂ).im ^ 2)) +
            4 / Real.pi * ((2 * T) / ((2 * T) ^ 2 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left h (hw ρ)
      _ = _ := by ring
  have valuation_subring_integral : 0 ≤ T := by linarith
  have sg : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2)) :=
    Summable.of_nonneg_of_le (fun ρ => mul_nonneg (hw ρ) (le_min (by positivity) (by positivity)))
      hle h_combined
  unfold Core.sum_analytic_order_times_real_function
  calc _ ≤ _ := Summable.tsum_le_tsum hle sg h_combined
    _ = _ := by
      rw [Summable.tsum_add ((h_proj_onto_lie.mul_left _).add (s1.mul_left _)) (s2.mul_left _),
        Summable.tsum_add (h_proj_onto_lie.mul_left _) (s1.mul_left _), tsum_mul_left, tsum_mul_left,
        tsum_mul_left]

theorem product_core_bound {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.core_conditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.functional_equation_symmetry (fun s => ∏ j ∈ S, F j s)) (T : ℝ) (hT : 1 ≤ T) :
    ∑ j ∈ S, Core.sum_analytic_order_times_real_function (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) ≤
      explicit_constant_expression_zeta_zero_counting_bounds (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) T := by
  have key : ∀ j ∈ S, Core.sum_analytic_order_times_real_function (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) ≤
      2 / Real.pi * Core.sum_analytic_order_times_real_function (F j)
          (fun ρ => ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * Core.sum_analytic_order_times_real_function (F j) (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * Core.sum_analytic_order_times_real_function (F j) (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2)) := by
    intro j hj
    obtain ⟨hd, hG, hz, -⟩ := hF j hj
    exact weighted_sum_bound_via_integral (F j) hd hG hz T hT
  have hI := product_l_function_integral_bound S F c m a b Q hF hsym (2 * T) (by linarith)
  have h1 := sum_core_bound S F c m a b Q hF hsym (3 / 2) (by norm_num)
  have h2 := sum_core_bound S F c m a b Q hF hsym (2 * T) (by linarith)
  have v1 := von_mangoldt_lseries_bound_11_10 (1 / 2 + 3 / 2) (by norm_num)
  have v2 := von_mangoldt_lseries_bound_11_10 (1 / 2 + 2 * T) (by linarith)
  have hπ : 0 < Real.pi := Real.pi_pos
  have nonvanishing_log_representation : Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) ≤ 0 :=
    Real.log_nonpos (by positivity) (by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three])
  have hA : (0 : ℝ) ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hM : (0 : ℝ) ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have e1 : (1 / (3 / 2 + 1 / 2) + 1 / (3 / 2 - 1 / 2) : ℝ) = 3 / 2 := by norm_num
  rw [e1] at h1
  have hA1 := mul_le_mul_of_nonneg_left
    (show Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) / 2 + dirichlet_series_von_mangoldt (1 / 2 + 3 / 2) ≤ 3 / 2 by linarith) hA
  have hA2 := mul_le_mul_of_nonneg_left
    (show Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + dirichlet_series_von_mangoldt (1 / 2 + 2 * T) ≤
      Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10 by linarith) hA
  have bound_iterated := mul_le_mul_of_nonneg_left hI (le_of_lt (div_pos two_pos hπ))
  have c2 : (∑ j ∈ S, Core.sum_analytic_order_times_real_function (F j) (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2))) ≤
      (∑ j ∈ S, Real.log (Q j)) / 2 + 3 / 2 * (∑ j ∈ S, (m j : ℝ)) +
        3 / 2 * (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) := by linarith
  have abs_le_one_cases : (∑ j ∈ S, Core.sum_analytic_order_times_real_function (F j) (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2))) ≤
      (∑ j ∈ S, Real.log (Q j)) / 2 +
        (∑ j ∈ S, (m j : ℝ)) * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
        (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) *
          (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10) := by linarith
  have k_leq_R_bound := mul_le_mul_of_nonneg_left c2 (le_of_lt (div_pos (by norm_num : (0:ℝ) < 8) hπ))
  have card_le_two_pow_T := mul_le_mul_of_nonneg_left abs_le_one_cases (le_of_lt (div_pos (by norm_num : (0:ℝ) < 4) hπ))
  calc _ ≤ ∑ j ∈ S, (2 / Real.pi * Core.sum_analytic_order_times_real_function (F j)
          (fun ρ => ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * Core.sum_analytic_order_times_real_function (F j) (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * Core.sum_analytic_order_times_real_function (F j) (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2))) :=
        Finset.sum_le_sum key
    _ = 2 / Real.pi * ∑ j ∈ S, Core.sum_analytic_order_times_real_function (F j)
          (fun ρ => ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * ∑ j ∈ S, Core.sum_analytic_order_times_real_function (F j) (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * ∑ j ∈ S, Core.sum_analytic_order_times_real_function (F j)
          (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ _ := by
        unfold explicit_constant_expression_zeta_zero_counting_bounds
        linarith

end zeta_zero_counting_bounds
end invariant_function_structure

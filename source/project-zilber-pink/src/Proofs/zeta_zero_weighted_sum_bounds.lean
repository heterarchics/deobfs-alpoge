import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.gamma_log_expression
import Proofs.zeta_zero_sum_growth_bound
import Proofs.trig_sum_expansion
import Proofs.lseries_analytic_bounds
import Proofs.lfunc_log_derivative
import Proofs.dirichlet_series_mangoldt
import Proofs.zeta_partial_integral
import Proofs.zeta_partial_integral_bounds
import Proofs.zeta_function_difference
import Proofs.zeta_zero_integral_bounds_2
import Proofs.zeta_zero_summability
import Proofs.core_log_gamma_bound
import Proofs.von_mangoldt_lseries_bounds
import Proofs.zeta_residue_bound

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

private theorem summable_analytic_order_times_weight (F : ℂ → ℂ) (hd : Differentiable ℂ F) (hG : Core.growth_bound_exp_one_half_power F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (g : ℂ → ℝ) (C : ℝ)
    (hg0 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ g ρ) (hg : ∀ ρ : ℂ, F ρ = 0 → g ρ ≤ C * (1 / (1 + ρ.im ^ 2))) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ) := by
  refine Summable.of_nonneg_of_le (fun ρ => mul_nonneg (by positivity) (hg0 ρ ρ.2)) (fun ρ => ?_)
    ((summable_analytic_order_times_inverse_imag_sq F hd hG hz).mul_left C)
  have h1 := mul_le_mul_of_nonneg_left (hg ρ ρ.2)
    (by positivity : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ))
  calc _ ≤ _ := h1
    _ = C * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 / (1 + (ρ : ℂ).im ^ 2))) := by ring

private theorem monotone_weighted_sum_over_zeros (F : ℂ → ℂ) (g g' : ℂ → ℝ) (hg0 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ g ρ)
    (hgg : ∀ ρ : ℂ, F ρ = 0 → g ρ ≤ g' ρ)
    (hs : Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g' ρ)) :
    Core.sum_analytic_order_times_real_function F g ≤ Core.sum_analytic_order_times_real_function F g' := by
  have hle : ∀ ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g ρ ≤
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * g' ρ :=
    fun ρ => mul_le_mul_of_nonneg_left (hgg ρ ρ.2) (by positivity)
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun ρ => mul_nonneg (by positivity) (hg0 ρ ρ.2)) hle hs) hs

private theorem norm_sq_lower_bound_on_critical_line (ρ : ℂ) (hρ : ρ.re = 1 / 2) : (1 + ρ.im ^ 2) / 4 ≤ ‖ρ‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, hρ]
  nlinarith [sq_nonneg ρ.im]

private theorem rational_function_inequality_zeta_zero_counting_bounds_2 (ρ : ℂ) : 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2) ≤ 3 / 2 * (1 / (1 + ρ.im ^ 2)) := by
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg ρ.im])

private theorem swap_summation_order {ι : Type*} (S : Finset ι) (w : ι → ℂ) (c : ι → ℕ → ℂ) (N : ℕ) (z : ℂ) :
    ∑ n ∈ Finset.Iic N, (∑ j ∈ S, w j * c j n) * (z - n) =
      ∑ j ∈ S, w j * ∑ n ∈ Finset.Iic N, c j n * (z - n) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun n _ => by ring))

private theorem split_algebra_map_by_predicate {ι : Type*} (S : Finset ι) (w R R' μ : ι → ℂ) (h t : ℂ) :
    (∑ j ∈ S, w j * R' j - ∑ j ∈ S, w j * R j) - h * (∑ j ∈ S, w j * μ j) * t =
      ∑ j ∈ S, w j * ((R' j - R j) - h * μ j * t) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem product_log_bound_zeta_zero_counting_bounds {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.core_conditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.functional_equation_symmetry (fun s => ∏ j ∈ S, F j s)) :
    ∑ j ∈ S, Core.sum_analytic_order_times_real_function (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖) ≤
      (∑ j ∈ S, Real.log (Q j)) + 3 * (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) +
        3 * (∑ j ∈ S, (m j : ℝ)) := by
  have hP := sum_core_bound S F c m a b Q hF hsym (3 / 2) (by norm_num)
  have hj : ∀ j ∈ S, Core.sum_analytic_order_times_real_function (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖) ≤
      2 * Core.sum_analytic_order_times_real_function (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
    intro j h_mem_filter_10
    obtain ⟨hd, hG, hz, -⟩ := hF j h_mem_filter_10
    have hs := summable_analytic_order_times_weight (F j) hd hG hz (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) (3 / 2)
      (fun ρ _ => by positivity) (fun ρ _ => rational_function_inequality_zeta_zero_counting_bounds_2 ρ)
    calc Core.sum_analytic_order_times_real_function (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖)
        ≤ Core.sum_analytic_order_times_real_function (F j) (fun ρ => 2 * (3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2))) :=
          monotone_weighted_sum_over_zeros _ _ _ (fun ρ _ => by positivity) (fun ρ hρ => Core.critical_line_inverse_bound ρ (hz ρ hρ))
            ((hs.mul_left 2).congr (fun ρ => by ring))
      _ = 2 * Core.sum_analytic_order_times_real_function (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
          unfold Core.sum_analytic_order_times_real_function
          rw [← tsum_mul_left]
          congr 1
          funext ρ
          ring
  have hA : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg (fun j _ => by positivity)
  have hM : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg (fun j _ => by positivity)
  have nonvanishing_log_representation : Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) < 0 :=
    Real.log_neg (by positivity) (by rw [div_lt_one (by positivity)]; linarith [Real.pi_gt_three])
  have boolean_component_weight : dirichlet_series_von_mangoldt (1 / 2 + 3 / 2) ≤ 11 / 10 := von_mangoldt_lseries_bound_11_10 _ (by norm_num)
  have hX := mul_le_mul_of_nonneg_left
    (by linarith : Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) / 2 + dirichlet_series_von_mangoldt (1 / 2 + 3 / 2) ≤ 11 / 10) hA
  have hnum : (1 : ℝ) / (3 / 2 + 1 / 2) + 1 / (3 / 2 - 1 / 2) = 3 / 2 := by norm_num
  rw [hnum] at hP
  calc ∑ j ∈ S, Core.sum_analytic_order_times_real_function (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖)
      ≤ ∑ j ∈ S, 2 * Core.sum_analytic_order_times_real_function (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) :=
        Finset.sum_le_sum hj
    _ = 2 * ∑ j ∈ S, Core.sum_analytic_order_times_real_function (F j) (fun ρ => 3 / 2 / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
        rw [Finset.mul_sum]
    _ ≤ _ := by nlinarith [hP, hX]

private theorem approximation_error_bound_zeta_zero_counting_bounds_3 (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : Core.core_conditions F c m a b Q) (x h T : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (analytic_approx_3 : 1 ≤ T)
    (hT : 2 * (x + h) / h ≤ T) :
    ‖(∑ n ∈ Finset.Iic ⌊x + h⌋₊, c n * (((x + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n)) -
      (h : ℂ) * (m : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ)‖ ≤
      h * ((m : ℝ) * (Real.log (x + h) + 1) + ((a + b : ℕ) : ℝ) * (Real.log (x + h) + 3 / 2) +
        √(x + h) * Core.sum_analytic_order_times_real_function F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.sum_analytic_order_times_real_function F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
  obtain ⟨hd, hG, hz, -⟩ := id hF
  have hG' : Core.growth_bound_exp_one_half_power F := hG
  have h2 : F 2 ≠ 0 := fun h0 => by
    have := hz 2 h0
    norm_num at this
  have hxh : 2 ≤ x + h := by linarith
  have hxy : x ≤ x + h := by linarith
  have valuation_subring_integral : 0 ≤ T := by linarith
  rw [Core.sum_formula_with_trig_expansion F c m a b Q hF (x + h) hxh, Core.sum_formula_with_trig_expansion F c m a b Q hF x hx]
  have hS : ∀ z : ℝ, 2 ≤ z → Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℂ) * Core.riemann_zeta_partial_integral z ρ) := fun z hz2 =>
    Core.summable_zeros_with_decay F hd hG' 2 h2 (Core.riemann_zeta_partial_integral z) _
      (fun ρ hρ => Core.residue_zeta_bounds.zeta_function_bound_residue_zeta_bounds z hz2 ρ (hz ρ hρ))
  have one_point_weighted_sum_probabilistic_independence_bounds : Core.sum_bound_bounded_arithmetic_instances_2 F (Core.riemann_zeta_partial_integral (x + h)) - Core.sum_bound_bounded_arithmetic_instances_2 F (Core.riemann_zeta_partial_integral x) =
      Core.sum_bound_bounded_arithmetic_instances_2 F (fun ρ => Core.riemann_zeta_partial_integral (x + h) ρ - Core.riemann_zeta_partial_integral x ρ) := by
    unfold Core.sum_bound_bounded_arithmetic_instances_2
    rw [← (hS _ hxh).tsum_sub (hS _ hx)]
    congr 1
    funext ρ
    ring
  have h1 : Core.riemann_zeta_partial_integral (x + h) 1 - Core.riemann_zeta_partial_integral x 1 = (h : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ) := by
    rw [core_function_difference_identity x (x + h) hx hxy]
    push_cast
    ring
  have key : ∀ poly_q P1' P0 h_transfer_var E E' O O' Z Z' : ℂ, P1' - poly_q = (h : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ) →
      ((m : ℂ) * (P1' + h_transfer_var) - (a : ℂ) * E' - (b : ℂ) * O' - Z') -
        ((m : ℂ) * (poly_q + P0) - (a : ℂ) * E - (b : ℂ) * O - Z) -
        (h : ℂ) * (m : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ) =
      (m : ℂ) * (h_transfer_var - P0) - (a : ℂ) * (E' - E) - (b : ℂ) * (O' - O) - (Z' - Z) := by
    intro poly_q P1' P0 h_transfer_var E E' O O' Z Z' H
    linear_combination (m : ℂ) * H
  rw [key _ _ _ _ _ _ _ _ _ _ h1, one_point_weighted_sum_probabilistic_independence_bounds]
  have omega1_relation : ‖Core.riemann_zeta_partial_integral (x + h) 0 - Core.riemann_zeta_partial_integral x 0‖ ≤ h * (Real.log (x + h) + 1) := by
    have := core_function_difference_bound x (x + h) hx hxy
    rwa [add_sub_cancel_left] at this
  have hE : ‖∑' k : ℕ, Core.riemann_zeta_partial_integral (x + h) (-(2 * (k : ℂ))) - ∑' k : ℕ, Core.riemann_zeta_partial_integral x (-(2 * (k : ℂ)))‖ ≤
      h * (Real.log (x + h) + 1) := by
    have := even_lattice_sum_difference_bound x (x + h) hx hxy
    rwa [add_sub_cancel_left] at this
  have hO : ‖∑' k : ℕ, Core.riemann_zeta_partial_integral (x + h) (-(2 * (k : ℂ) + 1)) -
      ∑' k : ℕ, Core.riemann_zeta_partial_integral x (-(2 * (k : ℂ) + 1))‖ ≤ 3 / 2 * h := by
    have := odd_lattice_sum_difference_bound x (x + h) hx hxy
    rwa [add_sub_cancel_left] at this

  have hmn0 : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) :=
    fun ρ _ => le_min (by positivity) (div_nonneg valuation_subring_integral (sq_nonneg _))
  have h_rho_bound_2 : ∀ ρ : ℂ, F ρ = 0 → min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) ≤ 4 * T * (1 / (1 + ρ.im ^ 2)) := by
    intro ρ hρ
    have hq := norm_sq_lower_bound_on_critical_line ρ (hz ρ hρ)
    calc min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) ≤ T / ‖ρ‖ ^ 2 := min_le_right _ _
      _ ≤ T / ((1 + ρ.im ^ 2) / 4) := div_le_div_of_nonneg_left valuation_subring_integral (by positivity) hq
      _ = 4 * T * (1 / (1 + ρ.im ^ 2)) := by field_simp
  have h_rho_norm_bound : ∀ ρ : ℂ, F ρ = 0 → 0 ≤ 1 / ‖ρ * (ρ + 1)‖ := fun ρ _ => by positivity
  have h_reciprocal_bound : ∀ ρ : ℂ, F ρ = 0 → 1 / ‖ρ * (ρ + 1)‖ ≤ 3 * (1 / (1 + ρ.im ^ 2)) := by
    intro ρ hρ
    calc 1 / ‖ρ * (ρ + 1)‖ ≤ 2 * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := Core.critical_line_inverse_bound ρ (hz ρ hρ)
      _ ≤ 2 * (3 / 2 * (1 / (1 + ρ.im ^ 2))) := by gcongr; exact rational_function_inequality_zeta_zero_counting_bounds_2 ρ
      _ = 3 * (1 / (1 + ρ.im ^ 2)) := by ring
  have P_holds_for_algebra_map := summable_analytic_order_times_weight F hd hG' hz _ _ hmn0 h_rho_bound_2
  have hsi := summable_analytic_order_times_weight F hd hG' hz _ _ h_rho_norm_bound h_reciprocal_bound
  have hΔ : ∀ ρ : ℂ, F ρ = 0 → ‖Core.riemann_zeta_partial_integral (x + h) ρ - Core.riemann_zeta_partial_integral x ρ‖ ≤
      h * (√(x + h) * min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) + 4 / ‖ρ * (ρ + 1)‖) := by
    intro ρ hρ
    refine (zeta_function_difference_bound x h hx hh ρ (hz ρ hρ)).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (min_le_min_left _ (div_le_div_of_nonneg_right hT (sq_nonneg _))) (Real.sqrt_nonneg _)) _) hh.le
  have h_linear_map : Core.sum_analytic_order_times_real_function F (fun ρ => h * (√(x + h) * min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) + 4 / ‖ρ * (ρ + 1)‖)) =
      h * (√(x + h) * Core.sum_analytic_order_times_real_function F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.sum_analytic_order_times_real_function F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
    unfold Core.sum_analytic_order_times_real_function
    calc _ = ∑' ρ : {ρ : ℂ // F ρ = 0}, ((h * √(x + h)) * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2)) + (4 * h) * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          (1 / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖))) := tsum_congr (fun ρ => by ring)
      _ = _ := by
          rw [(P_holds_for_algebra_map.mul_left _).tsum_add (hsi.mul_left _), tsum_mul_left, tsum_mul_left]
          ring
  have quadratic_form_bound_by_rank : Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
      (h * (√(x + h) * min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2) + 4 / ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖))) :=
    ((P_holds_for_algebra_map.mul_left (h * √(x + h))).add (hsi.mul_left (4 * h))).congr (fun ρ => by ring)
  have hzb : ‖Core.sum_bound_bounded_arithmetic_instances_2 F (fun ρ => Core.riemann_zeta_partial_integral (x + h) ρ - Core.riemann_zeta_partial_integral x ρ)‖ ≤
      h * (√(x + h) * Core.sum_analytic_order_times_real_function F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.sum_analytic_order_times_real_function F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
    rw [← h_linear_map]
    exact (Core.residue_sum_bound F _).trans (monotone_weighted_sum_over_zeros F _ _ (fun ρ _ => norm_nonneg _) hΔ quadratic_form_bound_by_rank)
  have hL : 0 ≤ Real.log (x + h) := Real.log_nonneg (by linarith)
  calc _ ≤ ‖(m : ℂ) * (Core.riemann_zeta_partial_integral (x + h) 0 - Core.riemann_zeta_partial_integral x 0)‖ +
        ‖(a : ℂ) * (∑' k : ℕ, Core.riemann_zeta_partial_integral (x + h) (-(2 * (k : ℂ))) - ∑' k : ℕ, Core.riemann_zeta_partial_integral x (-(2 * (k : ℂ))))‖ +
        ‖(b : ℂ) * (∑' k : ℕ, Core.riemann_zeta_partial_integral (x + h) (-(2 * (k : ℂ) + 1)) -
          ∑' k : ℕ, Core.riemann_zeta_partial_integral x (-(2 * (k : ℂ) + 1)))‖ +
        ‖Core.sum_bound_bounded_arithmetic_instances_2 F (fun ρ => Core.riemann_zeta_partial_integral (x + h) ρ - Core.riemann_zeta_partial_integral x ρ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left (norm_sub_le _ _) _)) _)
    _ ≤ (m : ℝ) * (h * (Real.log (x + h) + 1)) + (a : ℝ) * (h * (Real.log (x + h) + 1)) +
        (b : ℝ) * (3 / 2 * h) + h * (√(x + h) * Core.sum_analytic_order_times_real_function F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
        4 * Core.sum_analytic_order_times_real_function F (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
        gcongr
    _ ≤ _ := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) hh.le,
          mul_nonneg (mul_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b) hh.le) hL]

theorem sum_approximation_error_bound_zeta_zero_counting_bounds {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.core_conditions (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.functional_equation_symmetry (fun s => ∏ j ∈ S, F j s)) (w : ι → ℂ) (ω : ℝ)
    (hw : ∀ j ∈ S, ‖w j‖ ≤ ω) (x h T : ℝ) (hx : 2 ≤ x) (hh : 0 < h) (analytic_approx_3 : 1 ≤ T)
    (hT : 2 * (x + h) / h ≤ T) :
    ‖(∑ n ∈ Finset.Iic ⌊x + h⌋₊, (∑ j ∈ S, w j * c j n) * (((x + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊x⌋₊, (∑ j ∈ S, w j * c j n) * ((x : ℂ) - n)) -
      (h : ℂ) * (∑ j ∈ S, w j * (m j : ℂ)) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ)‖ ≤
      h * ω * (√(x + h) * explicit_constant_expression_zeta_zero_counting_bounds (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) T +
        4 * ((∑ j ∈ S, Real.log (Q j)) + 3 * (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) +
          3 * (∑ j ∈ S, (m j : ℝ))) +
        (∑ j ∈ S, (m j : ℝ)) * (Real.log (x + h) + 1) +
        (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) * (Real.log (x + h) + 3 / 2)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨ring_int_embedding, hj0⟩
  · simp [explicit_constant_expression_zeta_zero_counting_bounds]
  have hω : 0 ≤ ω := (norm_nonneg _).trans (hw ring_int_embedding hj0)
  rw [swap_summation_order S w c _ _, swap_summation_order S w c _ _]
  have e := split_algebra_map_by_predicate S w (fun j => ∑ n ∈ Finset.Iic ⌊x⌋₊, c j n * ((x : ℂ) - n))
    (fun j => ∑ n ∈ Finset.Iic ⌊x + h⌋₊, c j n * (((x + h : ℝ) : ℂ) - n)) (fun j => (m j : ℂ)) (h : ℂ)
    ((x + h / 2 - 3 / 2 : ℝ) : ℂ)
  beta_reduce at e
  rw [e]
  have hB := fun j (hj : j ∈ S) => approximation_error_bound_zeta_zero_counting_bounds_3 (F j) (c j) (m j) (a j) (b j) (Q j) (hF j hj) x h T hx hh analytic_approx_3 hT
  have jac_det_field := product_core_bound S F c m a b Q hF hsym T analytic_approx_3
  have hZ2 := product_log_bound_zeta_zero_counting_bounds S F c m a b Q hF hsym
  calc _ ≤ ∑ j ∈ S, ‖w j * ((∑ n ∈ Finset.Iic ⌊x + h⌋₊, c j n * (((x + h : ℝ) : ℂ) - n) -
          ∑ n ∈ Finset.Iic ⌊x⌋₊, c j n * ((x : ℂ) - n)) - (h : ℂ) * (m j : ℂ) * ((x + h / 2 - 3 / 2 : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ S, ω * (h * ((m j : ℝ) * (Real.log (x + h) + 1) +
          ((a j + b j : ℕ) : ℝ) * (Real.log (x + h) + 3 / 2) +
          √(x + h) * Core.sum_analytic_order_times_real_function (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
          4 * Core.sum_analytic_order_times_real_function (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖))) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        rw [norm_mul]
        exact mul_le_mul (hw j hj) (hB j hj) (norm_nonneg _) hω
    _ = h * ω * ((∑ j ∈ S, (m j : ℝ)) * (Real.log (x + h) + 1) +
          (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) * (Real.log (x + h) + 3 / 2) +
          √(x + h) * ∑ j ∈ S, Core.sum_analytic_order_times_real_function (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) +
          4 * ∑ j ∈ S, Core.sum_analytic_order_times_real_function (F j) (fun ρ => 1 / ‖ρ * (ρ + 1)‖)) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hh.le hω)
        nlinarith [mul_le_mul_of_nonneg_left jac_det_field (Real.sqrt_nonneg (x + h))]

end zeta_zero_counting_bounds
end invariant_function_structure

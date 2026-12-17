import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.zeta_zero_sum_growth_bound
import Proofs.zeta_perron_resolvent
import Proofs.trapezoidal_kernel_integral

namespace invariant_function_structure
namespace Core
namespace lseries_perron_resolvent

open Complex Filter Topology MeasureTheory

private lemma telescoping_sum_inverse_products (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp
    ring

private lemma partial_sum_inverse_products_le_one (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 1 := by
  rw [telescoping_sum_inverse_products]
  have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

private lemma summable_scaled_inverse_products (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun k : ℕ => x / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ∧
      ∑' k : ℕ, x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ x := by
  have hnn : ∀ k : ℕ, 0 ≤ x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := fun k => by positivity
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ n : ℕ, ∑ k ∈ Finset.range n, x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ x := by
    intro n
    have h := partial_sum_inverse_products_le_one n
    have : ∑ k ∈ Finset.range n, x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
        x * ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this]
    nlinarith
  exact ⟨summable_of_sum_range_le hnn valuation_bound_estimate_discriminant_solution_decomposition, Real.tsum_le_of_sum_range_le hnn valuation_bound_estimate_discriminant_solution_decomposition⟩

private lemma zeta_term_norm_bound_lseries_perron_resolvent (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) (k : ℕ) :
    ‖riemann_zeta_partial_integral x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖ ≤ x / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  set t : ℝ := 2 * ((k : ℝ) + 1) + r with h_t_def_2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ht : 2 ≤ t := by rw [h_t_def_2]; linarith
  have hs : (-(2 * (((k + 1 : ℕ)) : ℂ) + r)) = -((t : ℝ) : ℂ) := by
    rw [h_t_def_2]; push_cast; ring
  rw [hs]
  have h0 : -((t : ℝ) : ℂ) ≠ 0 := by
    rw [neg_ne_zero, Complex.ofReal_ne_zero]; linarith
  have h1 : -((t : ℝ) : ℂ) ≠ -1 := by
    intro h
    have h' : ((t : ℝ) : ℂ) = 1 := neg_inj.mp h
    rw [Complex.ofReal_eq_one] at h'
    linarith
  rw [zeta_function_closed_form x hx _ h0 h1]
  have he : -((t : ℝ) : ℂ) + 1 = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  have c_lt_two_pow : (2 : ℂ) ^ (((1 - t : ℝ)) : ℂ) = (((2 : ℝ) ^ (1 - t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hxc : (x : ℂ) ^ (((1 - t : ℝ)) : ℂ) = ((x ^ (1 - t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by linarith : (0 : ℝ) ≤ x)]
  rw [he, c_lt_two_pow, hxc]
  set a : ℝ := (2 : ℝ) ^ (1 - t) with a_norm_sq
  set b : ℝ := x ^ (1 - t) with b_def_2
  have finrank_eq_3 : (((x : ℂ) - 2) - ((x : ℂ) - 1) * (a : ℂ) + (b : ℂ)) / (-((t : ℝ) : ℂ) * ((1 - t : ℝ) : ℂ))
      = ((((x - 2) - (x - 1) * a + b) / (t * (t - 1)) : ℝ) : ℂ) := by
    push_cast
    have htc : ((t : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; linarith
    have h_matrix_product_lt_one : ((t : ℝ) : ℂ) - 1 ≠ 0 := by
      intro h
      have : ((t : ℝ) : ℂ) = 1 := by linear_combination h
      rw [Complex.ofReal_eq_one] at this
      linarith
    have h_one_minus_t_ne_zero : (1 : ℂ) - ((t : ℝ) : ℂ) ≠ 0 := by
      intro h; exact h_matrix_product_lt_one (by linear_combination -h)
    field_simp
    ring
  rw [finrank_eq_3, Complex.norm_real, Real.norm_eq_abs]
  have ha0 : 0 ≤ a := by rw [a_norm_sq]; positivity
  have corollary_Q : 0 ≤ b := by rw [b_def_2]; exact Real.rpow_nonneg (by linarith) _
  have imaginary_part_inequality : a ≤ 1 := by
    rw [a_norm_sq]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hb1 : b ≤ 1 := by
    rw [b_def_2]; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hD : 0 < t * (t - 1) := by nlinarith
  have hE : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  have h_one_le_pow_6 : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ t * (t - 1) := by rw [h_t_def_2]; nlinarith
  have hN : |(x - 2) - (x - 1) * a + b| ≤ x := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_div, abs_of_pos hD]
  exact div_le_div₀ (by linarith) hN hE h_one_le_pow_6

private lemma summable_norm_complex_terms (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Summable (fun k : ℕ => ‖riemann_zeta_partial_integral x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖) ∧
      ∑' k : ℕ, ‖riemann_zeta_partial_integral x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖ ≤ x := by
  obtain ⟨hs, hle⟩ := summable_scaled_inverse_products x (by linarith)
  have hs' : Summable (fun k : ℕ => ‖riemann_zeta_partial_integral x (-(2 * (((k + 1 : ℕ)) : ℂ) + r))‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (zeta_term_norm_bound_lseries_perron_resolvent x hx r hr) hs
  refine ⟨hs', le_trans ?_ hle⟩
  exact Summable.tsum_le_tsum (zeta_term_norm_bound_lseries_perron_resolvent x hx r hr) hs' hs

theorem summable_norm_even_complex_terms (x : ℝ) (hx : 2 ≤ x) (r : ℕ) (hr : r ≤ 1) :
    Summable (fun k : ℕ => ‖riemann_zeta_partial_integral x (-(2 * (k : ℂ) + r))‖) := by
  have h := (summable_norm_complex_terms x hx r hr).1
  exact (summable_nat_add_iff 1).mp h

theorem norm_sum_even_terms_bound (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (k : ℂ)))‖ ≤ x * Real.log x + 2 * x := by
  have h_approx_cond_3 := summable_norm_complex_terms x hx 0 (by norm_num)
  simp only [Nat.cast_zero, add_zero] at h_approx_cond_3
  have hS : Summable (fun k : ℕ => riemann_zeta_partial_integral x (-(2 * (k : ℂ)))) := by
    have h := summable_norm_even_complex_terms x hx 0 (by norm_num)
    simp only [Nat.cast_zero, add_zero] at h
    exact h.of_norm
  rw [hS.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, neg_zero]
  have h0 : ‖riemann_zeta_partial_integral x 0‖ ≤ x * Real.log x := by
    rw [at_zero_lseries_perron_resolvent x hx, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨a, b, _, _⟩ := bounds_lseries_perron_resolvent x hx
    constructor <;> nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)]
  have h1 : ‖∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (((k + 1 : ℕ)) : ℂ)))‖ ≤ x :=
    (norm_tsum_le_tsum_norm h_approx_cond_3.1).trans h_approx_cond_3.2
  refine (norm_add_le _ _).trans ((add_le_add h0 h1).trans ?_)
  linarith

theorem norm_sum_odd_terms_bound (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (k : ℂ) + 1))‖ ≤ 2 * x := by
  have h_approx_cond_3 := summable_norm_complex_terms x hx 1 le_rfl
  simp only [Nat.cast_one] at h_approx_cond_3
  have hS : Summable (fun k : ℕ => riemann_zeta_partial_integral x (-(2 * (k : ℂ) + 1))) := by
    have h := summable_norm_even_complex_terms x hx 1 le_rfl
    simp only [Nat.cast_one] at h
    exact h.of_norm
  rw [hS.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have h0 : ‖riemann_zeta_partial_integral x (-1)‖ ≤ x := by
    rw [at_neg_one_x x hx, Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨_, _, a, b⟩ := bounds_lseries_perron_resolvent x hx
    constructor <;> linarith
  have h1 : ‖∑' k : ℕ, riemann_zeta_partial_integral x (-(2 * (((k + 1 : ℕ)) : ℂ) + 1))‖ ≤ x :=
    (norm_tsum_le_tsum_norm h_approx_cond_3.1).trans h_approx_cond_3.2
  refine (norm_add_le _ _).trans ((add_le_add h0 h1).trans ?_)
  linarith

end lseries_perron_resolvent
end Core
end invariant_function_structure

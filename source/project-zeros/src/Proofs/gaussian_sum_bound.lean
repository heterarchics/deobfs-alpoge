module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

noncomputable section

namespace spectral_character_approximation.Filter.fiber_chart_growth

open MeasureTheory Set _root_.Filter Topology

private theorem antitone_integral_summable_bound (φ : ℝ → ℝ) (a : ℝ) (hφ : AntitoneOn φ (Ici a))
    (h0 : ∀ x, 0 ≤ φ x) (hi : IntegrableOn φ (Ioi a)) :
    Summable (fun k : ℕ => φ (a + k)) ∧
      (∫ x in Ioi a, φ x) ≤ ∑' k : ℕ, φ (a + k) ∧
      ∑' k : ℕ, φ (a + k) ≤ φ a + ∫ x in Ioi a, φ x := by
  have hmono : ∀ n : ℕ, AntitoneOn φ (Icc a (a + n)) := fun n => hφ.mono (fun x hx => hx.1)
  have integral_bound : ∀ n : ℕ, ∫ x in a..a + n, φ x ≤ ∫ x in Ioi a, φ x := by
    intro n
    rw [← intervalIntegral.integral_interval_add_Ioi hi
      (hi.mono_set (Ioi_subset_Ioi (le_add_of_nonneg_right (Nat.cast_nonneg n))))]
    have : 0 ≤ ∫ x in Ioi (a + n), φ x := setIntegral_nonneg measurableSet_Ioi (fun x _ => h0 x)
    linarith
  have hg : Summable (fun k : ℕ => φ (a + ((k + 1 : ℕ) : ℝ))) :=
    summable_of_sum_range_le (fun _ => h0 _)
      (fun n => (AntitoneOn.sum_le_integral (hmono n)).trans (integral_bound n))
  have h_valuation_bound : ∑' k : ℕ, φ (a + ((k + 1 : ℕ) : ℝ)) ≤ ∫ x in Ioi a, φ x :=
    Real.tsum_le_of_sum_range_le (fun _ => h0 _)
      (fun n => (AntitoneOn.sum_le_integral (hmono n)).trans (integral_bound n))
  have hs : Summable (fun k : ℕ => φ (a + k)) :=
    (summable_nat_add_iff 1).mp hg
  refine ⟨hs, ?_, ?_⟩
  · have hT : Tendsto (fun n : ℕ => ∫ x in a..a + n, φ x) atTop (𝓝 (∫ x in Ioi a, φ x)) :=
      intervalIntegral_tendsto_integral_Ioi a hi
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    exact le_of_tendsto' hT (fun n => (AntitoneOn.integral_le_sum (hmono n)).trans
      (hs.sum_le_tsum _ (fun i _ => h0 _)))
  · rw [hs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, add_zero]
    linarith

theorem gaussian_sum_approximation_gaussian_sum_quadratic_forms_3 (σ c : ℝ) (hσ : 0 < σ) :
    Summable (fun n : ℤ => Real.exp (-((n : ℝ) - c) ^ 2 / (2 * σ ^ 2))) ∧
      |∑' n : ℤ, Real.exp (-((n : ℝ) - c) ^ 2 / (2 * σ ^ 2)) - σ * Real.sqrt (2 * Real.pi)| ≤ 1 := by
  set f : ℝ → ℝ := fun x => Real.exp (-(x - c) ^ 2 / (2 * σ ^ 2)) with hf
  have hpos : ∀ x, 0 ≤ f x := fun x => (Real.exp_pos _).le
  have padic_val_bound : ∀ x, f x ≤ 1 := by
    intro x
    rw [hf, Real.exp_le_one_iff]
    have : 0 ≤ (x - c) ^ 2 / (2 * σ ^ 2) := by positivity
    rw [neg_div]; linarith
  have hcont : Continuous f := by rw [hf]; fun_prop
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  have hfeq : f = fun x => Real.exp (-(1 / (2 * σ ^ 2)) * (x - c) ^ 2) := by
    funext x; simp only [hf]; congr 1; ring
  have hint : Integrable f := by
    rw [hfeq]; exact (integrable_exp_neg_mul_sq hb).comp_sub_right c
  have hG : ∫ x, f x = σ * Real.sqrt (2 * Real.pi) := by
    rw [hfeq, integral_sub_right_eq_self (fun x => Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2)) c,
      integral_gaussian]
    have : Real.pi / (1 / (2 * σ ^ 2)) = σ ^ 2 * (2 * Real.pi) := by field_simp
    rw [this, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hanti : AntitoneOn f (Ici c) := by
    intro x hx y hy hxy
    simp only [mem_Ici] at hx hy
    have h2 : (x - c) ^ 2 ≤ (y - c) ^ 2 := by nlinarith
    simp only [hf]
    gcongr
  have hmono : MonotoneOn f (Iic c) := by
    intro x hx y hy hxy
    simp only [mem_Iic] at hx hy
    have h2 : (y - c) ^ 2 ≤ (x - c) ^ 2 := by nlinarith
    simp only [hf]
    gcongr
  set m : ℝ := (⌊c⌋ : ℝ) with hm
  have unitary_inverse_product : m ≤ c := Int.floor_le c
  have preservation : c ≤ m + 1 := (Int.lt_floor_add_one c).le
  have hR := antitone_integral_summable_bound f (m + 1) (hanti.mono (fun x hx => le_trans preservation hx)) hpos
    hint.integrableOn
  have antitone_on_neg : AntitoneOn (fun x => f (-x)) (Ici (-m)) := by
    intro x hx y hy hxy
    simp only [mem_Ici] at hx hy
    exact hmono (show -y ≤ c by linarith)
      (show -x ≤ c by linarith) (by linarith)
  have hL := antitone_integral_summable_bound (fun x => f (-x)) (-m) antitone_on_neg (fun x => hpos _)
    hint.comp_neg.integrableOn
  simp only [neg_neg, integral_comp_neg_Ioi] at hL
  set def_growth_condition := ∑' k : ℕ, f (m + 1 + k)
  set SL := ∑' k : ℕ, f (-(-m + k))
  have hsum : HasSum (fun n : ℤ => f n) (def_growth_condition + SL) := by
    have h1 : HasSum (fun k : ℕ => f (((k : ℤ) + (⌊c⌋ + 1) : ℤ) : ℝ)) def_growth_condition := by
      convert hR.1.hasSum using 2 with k
      push_cast; rw [hm]; ring_nf
    have h2 : HasSum (fun k : ℕ => f (((-((k : ℤ) + 1)) + (⌊c⌋ + 1) : ℤ) : ℝ)) SL := by
      convert hL.1.hasSum using 2 with k
      push_cast; rw [hm]; ring_nf
    have h3 := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => f ((n + (⌊c⌋ + 1) : ℤ) : ℝ)) h1 h2
    exact (Equiv.addRight (⌊c⌋ + 1)).hasSum_iff.mp h3
  refine ⟨hsum.summable, ?_⟩
  show |∑' n : ℤ, f n - σ * Real.sqrt (2 * Real.pi)| ≤ 1
  rw [hsum.tsum_eq, ← hG]
  have left_kernel_of_one_minus_eps := intervalIntegral.integral_interval_add_Ioi hint.integrableOn hint.integrableOn
    (a := m) (b := m + 1)
  have hT := intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn (b := m)
  set J := ∫ x in m..m + 1, f x
  have hii : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hcont.intervalIntegrable a b
  have hJ1 : J ≤ 1 := by
    have := intervalIntegral.integral_mono_on (by linarith : m ≤ m + 1) (hii m (m + 1))
      (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => padic_val_bound x)
    simpa using this
  have a_sq_le_j : (c - m) * f m ≤ ∫ x in m..c, f x := by
    have := intervalIntegral.integral_mono_on unitary_inverse_product (intervalIntegrable_const (c := f m)) (hii m c)
      (fun x hx => hmono (show m ≤ c from unitary_inverse_product) (show x ≤ c from hx.2) hx.1)
    simpa using this
  have h_det_product_inverse : (m + 1 - c) * f (m + 1) ≤ ∫ x in c..m + 1, f x := by
    have := intervalIntegral.integral_mono_on preservation (intervalIntegrable_const (c := f (m + 1)))
      (hii c (m + 1)) (fun x hx => hanti (show c ≤ x from hx.1) (show c ≤ m + 1 from preservation) hx.2)
    simpa using this
  have h_integral_split : J = (∫ x in m..c, f x) + ∫ x in c..m + 1, f x :=
    (intervalIntegral.integral_add_adjacent_intervals (hii m c) (hii c (m + 1))).symm
  have hp1 : (1 - (c - m)) * f m ≤ 1 - (c - m) :=
    mul_le_of_le_one_right (by linarith) (padic_val_bound m)
  have hp2 : (c - m) * f (m + 1) ≤ c - m := mul_le_of_le_one_right (by linarith) (padic_val_bound (m + 1))
  obtain ⟨-, hR1, valuation_compat⟩ := hR
  obtain ⟨-, complexification_tensor_lift, hL2⟩ := hL
  rw [abs_sub_le_iff]
  constructor <;> nlinarith

end spectral_character_approximation.Filter.fiber_chart_growth

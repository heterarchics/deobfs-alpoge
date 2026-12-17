import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

private lemma complex_shift_norm_bound (s : ℂ) (m : ℝ) (hm : 0 < m) :
    ‖s + (m : ℂ)‖ ≤ m * Real.exp (s.re * m⁻¹ + ‖s‖ ^ 2 / 2 * (m⁻¹) ^ 2) := by
  set x := s.re * m⁻¹ + ‖s‖ ^ 2 / 2 * (m⁻¹) ^ 2 with hx
  have h1 : ‖s + (m : ℂ)‖ ^ 2 = m ^ 2 + 2 * m * s.re + ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    ring
  have h2 : (m * Real.exp x) ^ 2 = m ^ 2 * Real.exp (2 * x) := by
    rw [mul_pow, sq (Real.exp x), ← Real.exp_add]
    ring_nf
  have h3 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h4 : m ^ 2 * (1 + 2 * x) = m ^ 2 + 2 * m * s.re + ‖s‖ ^ 2 := by
    rw [hx]
    field_simp
    ring
  have h5 : ‖s + (m : ℂ)‖ ^ 2 ≤ (m * Real.exp x) ^ 2 := by
    rw [h1, h2, ← h4]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have reduction_coordinate_height_dichotomy : 0 < m * Real.exp x := by positivity
  nlinarith [norm_nonneg (s + (m : ℂ))]

private lemma sum_inverse_squares_le_two_mellin_transform_zeta (n : ℕ) :
    ∑ j ∈ Finset.range n, (((j : ℝ) + 1)⁻¹) ^ 2 ≤ 2 := by
  have h : ∑ j ∈ Finset.range n, (((j : ℝ) + 1)⁻¹) ^ 2 =
      ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, one_div, inv_pow]
    norm_num
  rw [h]
  have h2 := sum_le_hasSum (Finset.range (n + 1)) (fun i _ => by positivity) hasSum_zeta_two
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

private lemma harmonic_sum_log_bounds (n : ℕ) (hn : 1 ≤ n) :
    Real.log n ≤ ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ ∧
      ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log n := by
  have he : ((harmonic n : ℚ) : ℝ) = ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ := by
    unfold harmonic
    push_cast
    rfl
  have h1 := log_add_one_le_harmonic n
  have h2 := harmonic_le_one_add_log n
  rw [he] at h1 h2
  refine ⟨le_trans ?_ h1, h2⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact Real.log_le_log hn' (by push_cast; linarith)

private lemma gamma_seq_inverse_norm_bound (s : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ‖(GammaSeq s n)⁻¹‖ ≤ ‖s‖ * Real.exp (‖s‖ + ‖s‖ ^ 2) := by
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn
  set H := ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ with hH
  set S := ∑ j ∈ Finset.range n, (((j : ℝ) + 1)⁻¹) ^ 2 with hS
  have hj : ∀ j : ℕ, ‖s + (((j + 1 : ℕ) : ℕ) : ℂ)‖ ≤
      ((j : ℝ) + 1) * Real.exp (s.re * ((j : ℝ) + 1)⁻¹ + ‖s‖ ^ 2 / 2 * (((j : ℝ) + 1)⁻¹) ^ 2) := by
    intro j
    have := complex_shift_norm_bound s ((j : ℝ) + 1) (by positivity)
    push_cast at this ⊢
    exact this
  have hP : ∏ j ∈ Finset.range n, ‖s + (((j + 1 : ℕ) : ℕ) : ℂ)‖ ≤
      (Nat.factorial n : ℝ) * Real.exp (s.re * H + ‖s‖ ^ 2 / 2 * S) := by
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hj j)).trans_eq ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    congr 1
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    rfl
  obtain ⟨one_le_h, h_coeff_vanishes_2⟩ := harmonic_sum_log_bounds n hn
  have hS2 : S ≤ 2 := sum_inverse_squares_le_two_mellin_transform_zeta n
  have hasFDeriv_re_of_hasDerivAt : s.re * (H - Real.log n) ≤ ‖s‖ := by
    have ha : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
    have moller_character_formula : 0 ≤ H - Real.log n := by linarith
    have moller_column_decomposition : H - Real.log n ≤ 1 := by linarith
    have e1 : s.re * (H - Real.log n) ≤ |s.re| * (H - Real.log n) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) moller_character_formula
    have e2 : |s.re| * (H - Real.log n) ≤ |s.re| * 1 :=
      mul_le_mul_of_nonneg_left moller_column_decomposition (abs_nonneg _)
    linarith
  have hE : s.re * H + ‖s‖ ^ 2 / 2 * S - Real.log n * s.re ≤ ‖s‖ + ‖s‖ ^ 2 := by
    have : ‖s‖ ^ 2 / 2 * S ≤ ‖s‖ ^ 2 := by nlinarith [sq_nonneg ‖s‖]
    nlinarith
  rw [GammaSeq, inv_div, norm_div, norm_mul, norm_prod, Finset.prod_range_succ',
    norm_natCast_cpow_of_pos (by omega), Complex.norm_natCast, Real.rpow_def_of_pos quadratic_form_real_part_nonnegativity]
  simp only [Nat.cast_zero, add_zero]
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ (by positivity)]
  have hsplit : Real.exp (s.re * H + ‖s‖ ^ 2 / 2 * S) =
      Real.exp (s.re * H + ‖s‖ ^ 2 / 2 * S - Real.log n * s.re) * Real.exp (Real.log n * s.re) := by
    rw [← Real.exp_add]
    ring_nf
  calc (∏ j ∈ Finset.range n, ‖s + (((j + 1 : ℕ) : ℕ) : ℂ)‖) * ‖s‖
      ≤ ((Nat.factorial n : ℝ) * Real.exp (s.re * H + ‖s‖ ^ 2 / 2 * S)) * ‖s‖ :=
        mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ = ‖s‖ * Real.exp (s.re * H + ‖s‖ ^ 2 / 2 * S - Real.log n * s.re) *
          (Real.exp (Real.log n * s.re) * (Nat.factorial n : ℝ)) := by
        rw [hsplit]
        ring
    _ ≤ ‖s‖ * Real.exp (‖s‖ + ‖s‖ ^ 2) * (Real.exp (Real.log n * s.re) * (Nat.factorial n : ℝ)) := by
        gcongr

private lemma gamma_inverse_norm_bound_mellin_transform_zeta_2 (s : ℂ) :
    ‖(Gamma s)⁻¹‖ ≤ ‖s‖ * Real.exp (‖s‖ + ‖s‖ ^ 2) := by
  by_cases h : Gamma s = 0
  · rw [h, inv_zero, norm_zero]
    positivity
  have ht : Filter.Tendsto (fun n => ‖(GammaSeq s n)⁻¹‖) Filter.atTop (nhds ‖(Gamma s)⁻¹‖) :=
    ((GammaSeq_tendsto_Gamma s).inv₀ h).norm
  exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨1, fun n hn => gamma_seq_inverse_norm_bound s n hn⟩)

private lemma gamma_inverse_norm_bound_mellin_transform_zeta_3 (s : ℂ) :
    ‖(Gamma s)⁻¹‖ ≤ Real.exp (1 + 2 * ‖s‖ ^ 2) := by
  calc ‖(Gamma s)⁻¹‖ ≤ ‖s‖ * Real.exp (‖s‖ + ‖s‖ ^ 2) := gamma_inverse_norm_bound_mellin_transform_zeta_2 s
    _ ≤ Real.exp ‖s‖ * Real.exp (‖s‖ + ‖s‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ‖s‖]) (Real.exp_pos _).le
    _ = Real.exp (2 * ‖s‖ + ‖s‖ ^ 2) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (1 + 2 * ‖s‖ ^ 2) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg (‖s‖ - 1)])

private lemma exp_quadratic_growth_absorption (f : ℂ → ℝ) (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ s, f s ≤ Real.exp (a + b * ‖s‖ ^ 2)) :
    ∃ C : ℝ, ∀ s : ℂ, f s ≤ C * Real.exp (C * ‖s‖ ^ 2) := by
  refine ⟨Real.exp a + b, fun s => (h s).trans ?_⟩
  rw [Real.exp_add]
  have h1 : Real.exp a ≤ Real.exp a + b := by linarith
  have h2 : Real.exp (b * ‖s‖ ^ 2) ≤ Real.exp ((Real.exp a + b) * ‖s‖ ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [Real.exp_pos a, sq_nonneg ‖s‖])
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

private lemma real_power_inverse_norm_bound (x : ℝ) (hx : 1 ≤ x) (w : ℂ) :
    ‖((x : ℂ) ^ w)⁻¹‖ ≤ Real.exp (x * ‖w‖) := by
  rw [norm_inv, norm_cpow_eq_rpow_re_of_pos (by linarith), Real.rpow_def_of_pos (by linarith),
    ← Real.exp_neg]
  apply Real.exp_le_exp.2
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have l_x_prime_eq : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]
  have hw : -w.re ≤ ‖w‖ := by linarith [neg_abs_le w.re, Complex.abs_re_le_norm w]
  nlinarith [mul_le_mul_of_nonneg_left hw hL, mul_le_mul_of_nonneg_right l_x_prime_eq (norm_nonneg w)]

theorem gamma_inverse_absorbed_bound : ∃ C : ℝ, ∀ s : ℂ, ‖(Gamma s)⁻¹‖ ≤ C * Real.exp (C * ‖s‖ ^ 2) :=
  exp_quadratic_growth_absorption _ 1 2 (by norm_num) gamma_inverse_norm_bound_mellin_transform_zeta_3

theorem real_gamma_inverse_absorbed_bound : ∃ C : ℝ, ∀ s : ℂ, ‖(Gammaℝ s)⁻¹‖ ≤ C * Real.exp (C * ‖s‖ ^ 2) := by
  refine exp_quadratic_growth_absorption _ 3 3 (by norm_num) (fun s => ?_)
  have hn1 : ‖-s / 2‖ = ‖s‖ / 2 := by rw [norm_div, norm_neg]; simp
  have hn2 : ‖s / 2‖ = ‖s‖ / 2 := by rw [norm_div]; simp
  rw [Gammaℝ, mul_inv, norm_mul]
  have h1 := real_power_inverse_norm_bound Real.pi (by linarith [Real.pi_gt_three]) (-s / 2)
  have h2 := gamma_inverse_norm_bound_mellin_transform_zeta_3 (s / 2)
  rw [hn1] at h1
  rw [hn2] at h2
  calc ‖((Real.pi : ℂ) ^ (-s / 2))⁻¹‖ * ‖(Gamma (s / 2))⁻¹‖
      ≤ Real.exp (Real.pi * (‖s‖ / 2)) * Real.exp (1 + 2 * (‖s‖ / 2) ^ 2) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (Real.pi * (‖s‖ / 2) + (1 + 2 * (‖s‖ / 2) ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (3 + 3 * ‖s‖ ^ 2) := by
        apply Real.exp_le_exp.2
        have hp : Real.pi ≤ 4 := Real.pi_le_four
        have : Real.pi * (‖s‖ / 2) ≤ 2 * ‖s‖ := by nlinarith [norm_nonneg s]
        nlinarith [sq_nonneg (‖s‖ - 1), norm_nonneg s]

theorem complex_gamma_inverse_absorbed_bound : ∃ C : ℝ, ∀ s : ℂ, ‖(Gammaℂ s)⁻¹‖ ≤ C * Real.exp (C * ‖s‖ ^ 2) := by
  refine exp_quadratic_growth_absorption _ 5 6 (by norm_num) (fun s => ?_)
  have hc : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [Gammaℂ, mul_inv, mul_inv, norm_mul, norm_mul, hc]
  have h1 := real_power_inverse_norm_bound (2 * Real.pi) (by linarith [Real.pi_gt_three]) (-s)
  have h2 := gamma_inverse_norm_bound_mellin_transform_zeta_3 s
  rw [norm_neg] at h1
  have h0 : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by simp
  rw [h0]
  calc 1 / 2 * ‖(((2 * Real.pi : ℝ) : ℂ) ^ (-s))⁻¹‖ * ‖(Gamma s)⁻¹‖
      ≤ 1 * Real.exp (2 * Real.pi * ‖s‖) * Real.exp (1 + 2 * ‖s‖ ^ 2) := by
        gcongr
        norm_num
    _ = Real.exp (2 * Real.pi * ‖s‖ + (1 + 2 * ‖s‖ ^ 2)) := by
        rw [one_mul, ← Real.exp_add]
    _ ≤ Real.exp (5 + 6 * ‖s‖ ^ 2) := by
        apply Real.exp_le_exp.2
        have hp : Real.pi ≤ 4 := Real.pi_le_four
        have : 2 * Real.pi * ‖s‖ ≤ 8 * ‖s‖ := by nlinarith [norm_nonneg s]
        nlinarith [sq_nonneg (‖s‖ - 1), norm_nonneg s]

end mellin_transform_zeta

end invariant_function_structure

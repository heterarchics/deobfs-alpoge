import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

def ennreal_weight_function (u : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1 / (‖u‖ * (1 + ‖u‖) ^ 3))

theorem weight_function_integrable_mordell_heights_and_laurent_derivatives : ∫⁻ u, ennreal_weight_function u < ⊤ := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hT : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have existence_special_eigenvector : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • ennreal_weight_function (Complex.polarCoord.symm p) ≤
        ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) * Set.indicator (Set.Ioo (-π) π) 1 p.2 := by
    intro p hp
    rw [polarCoord_target] at hp
    obtain ⟨h1, h2⟩ := hp
    have h_coeff_eq_15 : (0 : ℝ) < p.1 := h1
    rw [Set.indicator_of_mem h2, Pi.one_apply, mul_one, ennreal_weight_function, Complex.norm_polarCoord_symm,
      abs_of_pos h_coeff_eq_15, smul_eq_mul, ← ENNReal.ofReal_mul h_coeff_eq_15.le]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.norm_eq_abs, abs_of_pos h_coeff_eq_15, Real.rpow_neg (by positivity)]
    have : (1 + p.1) ^ (3 : ℝ) = (1 + p.1) ^ (3 : ℕ) := by norm_cast
    rw [this]
    apply le_of_eq
    field_simp
  have hG : ∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ))) < ⊤ :=
    finite_integral_one_add_norm (E := ℝ) (μ := volume) (r := 3) (by norm_num)
  have hH : ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y < ⊤ := by
    rw [lintegral_indicator measurableSet_Ioo]
    simp
  calc ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ennreal_weight_function (Complex.polarCoord.symm p)
      ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_mono' hT existence_special_eigenvector
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((1 + ‖p.1‖) ^ (-(3 : ℝ))) *
          Set.indicator (Set.Ioo (-π) π) 1 p.2 := setLIntegral_le_lintegral _ _
    _ = (∫⁻ x : ℝ, ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ)))) *
          ∫⁻ y : ℝ, Set.indicator (Set.Ioo (-π) π) (1 : ℝ → ℝ≥0∞) y := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul
          (show AEMeasurable (fun x : ℝ => ENNReal.ofReal ((1 + ‖x‖) ^ (-(3 : ℝ)))) volume by
            fun_prop)
          ((measurable_one.indicator measurableSet_Ioo).aemeasurable)
    _ < ⊤ := ENNReal.mul_lt_top hG hH

theorem two_point_norm_bound {W x y : ℂ} {K : ℝ} (hK : 0 ≤ K) (hx : W ≠ x) (hy : W ≠ y)
    (hxy : ‖x‖ ≤ K * ‖x - y‖) :
    ‖W‖ / (‖W - x‖ * ‖W - y‖) ≤ (K + 1) * (1 / ‖W - x‖ + 1 / ‖W - y‖) := by
  have hA : 0 < ‖W - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hB : 0 < ‖W - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have h1 : ‖W‖ ≤ ‖W - x‖ + ‖x‖ := by
    have := norm_sub_norm_le W x; linarith
  have h2 : ‖x - y‖ ≤ ‖W - x‖ + ‖W - y‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub x W y
    rw [norm_sub_rev x W] at this; exact this
  have e : (K + 1) * (1 / ‖W - x‖ + 1 / ‖W - y‖) =
      (K + 1) * (‖W - x‖ + ‖W - y‖) / (‖W - x‖ * ‖W - y‖) := by
    field_simp; ring
  rw [e, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hK]

theorem three_point_norm_bound {W a b c : ℂ} {K : ℝ} (hK : 0 ≤ K) (ha : W ≠ a) (hb : W ≠ b)
    (hc : W ≠ c) (hab : ‖a‖ ≤ K * ‖a - b‖) (hac : ‖a‖ ≤ K * ‖a - c‖) (hbc : ‖b‖ ≤ K * ‖b - c‖) :
    ‖W‖ ^ 2 / (‖W - a‖ * ‖W - b‖ * ‖W - c‖) ≤
      (K + 1) ^ 2 * (1 / ‖W - a‖ + 1 / ‖W - b‖ + 2 / ‖W - c‖) := by
  have hA : 0 < ‖W - a‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have hB : 0 < ‖W - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have hC : 0 < ‖W - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have hA' := hA.ne'
  have hB' := hB.ne'
  have hC' := hC.ne'
  have e : ‖W‖ ^ 2 / (‖W - a‖ * ‖W - b‖ * ‖W - c‖) =
      ‖W‖ / (‖W - a‖ * ‖W - b‖) * (‖W‖ / ‖W - c‖) := by
    field_simp
  have h1 := two_point_norm_bound hK ha hb hab
  have h2 := two_point_norm_bound hK ha hc hac
  have h3 := two_point_norm_bound hK hb hc hbc
  rw [e]
  calc ‖W‖ / (‖W - a‖ * ‖W - b‖) * (‖W‖ / ‖W - c‖)
      ≤ (K + 1) * (1 / ‖W - a‖ + 1 / ‖W - b‖) * (‖W‖ / ‖W - c‖) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (K + 1) * (‖W‖ / (‖W - a‖ * ‖W - c‖) + ‖W‖ / (‖W - b‖ * ‖W - c‖)) := by
        field_simp
    _ ≤ (K + 1) * ((K + 1) * (1 / ‖W - a‖ + 1 / ‖W - c‖) +
          (K + 1) * (1 / ‖W - b‖ + 1 / ‖W - c‖)) := by
        gcongr
    _ = (K + 1) ^ 2 * (1 / ‖W - a‖ + 1 / ‖W - b‖ + 2 / ‖W - c‖) := by ring

def real_weight_function_mordell_heights_and_laurent_derivatives (u : ℂ) : ℝ := 1 / (‖u‖ * (1 + ‖u‖) ^ 3)

theorem real_weight_nonneg (u : ℂ) : 0 ≤ real_weight_function_mordell_heights_and_laurent_derivatives u := by
  unfold real_weight_function_mordell_heights_and_laurent_derivatives; positivity

theorem product_reciprocal_bound {W : ℂ} (r : Fin 4 → ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖r i - r j‖) (hW : ∀ i, W ≠ r i) :
    ∏ i, 1 / ‖W - r i‖ ≤ (4 / δ) ^ 3 * ∑ i, real_weight_function_mordell_heights_and_laurent_derivatives (W - r i) := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_min_image Finset.univ (fun i => ‖W - r i‖) Finset.univ_nonempty
  have hm0 : 0 < ‖W - r j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW j))
  have h_integrable_9 : ∀ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ ≤ 4 / (δ * (1 + ‖W - r j‖)) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have h1 := hsep i j hij
    have h2 : ‖r i - r j‖ ≤ ‖W - r i‖ + ‖W - r j‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (r i) W (r j)
      rwa [norm_sub_rev (r i) W] at this
    have h3 := hj i (Finset.mem_univ _)
    have hpos : 0 < ‖W - r i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hW i))
    rw [div_le_div_iff₀ hpos (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hδ2) hm0.le]
  calc ∏ i, 1 / ‖W - r i‖ = 1 / ‖W - r j‖ * ∏ i ∈ Finset.univ.erase j, 1 / ‖W - r i‖ :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    _ ≤ 1 / ‖W - r j‖ * ∏ i ∈ Finset.univ.erase j, (4 / (δ * (1 + ‖W - r j‖))) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => by positivity) h_integrable_9)
          (by positivity)
    _ = (4 / δ) ^ 3 * real_weight_function_mordell_heights_and_laurent_derivatives (W - r j) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j)]
        simp only [Finset.card_univ, Fintype.card_fin, real_weight_function_mordell_heights_and_laurent_derivatives]
        have h1 : 0 < 1 + ‖W - r j‖ := by positivity
        rw [div_pow, div_pow]
        field_simp
        rw [show (4 : ℕ) - 1 = 3 from rfl, mul_pow]
        ring
    _ ≤ (4 / δ) ^ 3 * ∑ i, real_weight_function_mordell_heights_and_laurent_derivatives (W - r i) := by
        gcongr
        exact Finset.single_le_sum (f := fun i => real_weight_function_mordell_heights_and_laurent_derivatives (W - r i))
          (fun i _ => real_weight_nonneg _) (Finset.mem_univ j)

def complex_one_half_plus_sqrt2_over_2 : ℂ := ⟨1 / 2, √2 / 2⟩

def complex_one_half_minus_sqrt2_over_2 : ℂ := ⟨1 / 2, -(√2 / 2)⟩

def sqrt_three_u_minus_four_u_sq (u : ℝ) : ℝ := √(3 * u - 4 * u ^ 2)

def sqrt_discriminant_u (u : ℝ) : ℝ := √((1 - 2 * u) ^ 2 - u)

def complex_root_plus_u (u : ℝ) : ℂ := ⟨2 * u, sqrt_three_u_minus_four_u_sq u⟩

def complex_root_minus_u (u : ℝ) : ℂ := ⟨2 * u, -sqrt_three_u_minus_four_u_sq u⟩

def real_root_a_u (u : ℝ) : ℝ := -(1 - 2 * u) + sqrt_discriminant_u u

def real_root_b_u (u : ℝ) : ℝ := -(1 - 2 * u) - sqrt_discriminant_u u

theorem factor_quadratic_3_4 (W : ℂ) : (W - complex_one_half_plus_sqrt2_over_2) * (W - complex_one_half_minus_sqrt2_over_2) = W ^ 2 - W + 3 / 4 := by
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((√2 : ℝ) : ℂ) ^ 2) / 4) * Complex.I_sq + (1 / 4) * hs

theorem factor_quadratic_u {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) (W : ℂ) :
    (W - complex_root_plus_u u) * (W - complex_root_minus_u u) = W ^ 2 - 4 * u * W + 3 * u := by
  have hb : ((sqrt_three_u_minus_four_u_sq u : ℝ) : ℂ) ^ 2 = 3 * u - 4 * u ^ 2 := by
    rw [← Complex.ofReal_pow, sqrt_three_u_minus_four_u_sq, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [complex_root_plus_u, complex_root_minus_u, Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
  push_cast
  linear_combination (-(((sqrt_three_u_minus_four_u_sq u : ℝ) : ℂ) ^ 2)) * Complex.I_sq + hb

theorem factor_quadratic_real_roots_u {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 8) (W : ℂ) :
    (W - real_root_a_u u) * (W - real_root_b_u u) = W ^ 2 + (2 - 4 * u) * W + u := by
  have hn : ((sqrt_discriminant_u u : ℝ) : ℂ) ^ 2 = (1 - 2 * u) ^ 2 - u := by
    rw [← Complex.ofReal_pow, sqrt_discriminant_u, Real.sq_sqrt (by nlinarith)]; push_cast; ring
  rw [real_root_a_u, real_root_b_u]
  push_cast
  linear_combination -hn

theorem eval_poly_factorization {t : ℕ} (ht : 200 ≤ t) (W : ℂ) :
    (combined_field_map (t : ℂ)).eval (1 - W) = ((t : ℂ) + 1) ^ 2 * 4 *
      ((W - complex_one_half_plus_sqrt2_over_2) * (W - complex_one_half_minus_sqrt2_over_2)) *
      ((W - complex_root_plus_u (1 / ((t : ℝ) + 1))) * (W - complex_root_minus_u (1 / ((t : ℝ) + 1)))) *
      ((W - real_root_a_u (1 / ((t : ℝ) + 1))) * (W - real_root_b_u (1 / ((t : ℝ) + 1)))) := by
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  have hu0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hu1 : 1 / ((t : ℝ) + 1) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [factor_quadratic_3_4, factor_quadratic_u hu0 (by linarith), factor_quadratic_real_roots_u hu0 hu1]
  have kernel_nonzero : (t : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero t
  simp only [combined_field_map, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_ofNat,
    eval_one]
  push_cast
  field_simp
  ring

def min_pairwise_distance_sum (u : ℝ) (x W : ℂ) : ℝ :=
  ∑ j, real_weight_function_mordell_heights_and_laurent_derivatives (W - ![x, complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2, (real_root_b_u u : ℂ)] j)

theorem pairwise_distance_lower_bound_mordell_heights_and_laurent_derivatives (x : ℂ) (d : ℝ) (hx1 : -1 / 4 ≤ x.re) (hx2 : x.re ≤ 1 / 4)
    (hd : d ≤ -1 / 2) (i j : Fin 4) (hij : i ≠ j) :
    1 / 4 ≤ ‖![x, complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2, (d : ℂ)] i -
      ![x, complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2, (d : ℂ)] j‖ := by
  have hasFDeriv_re_of_hasDerivAt : ∀ p q : ℂ, (1 / 4 ≤ p.re - q.re ∨ 1 / 4 ≤ q.re - p.re) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_re_le_norm (p - q))
    rw [Complex.sub_re]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.re - q.re); linarith
  have hasFDeriv_im_of_hasDerivAt : ∀ p q : ℂ, (1 / 4 ≤ p.im - q.im ∨ 1 / 4 ≤ q.im - p.im) → 1 / 4 ≤ ‖p - q‖ := by
    intro p q h
    refine le_trans ?_ (Complex.abs_im_le_norm (p - q))
    rw [Complex.sub_im]
    rcases h with h | h
    · exact le_trans h (le_abs_self _)
    · have := neg_le_abs (p.im - q.im); linarith
  have hs : (1 : ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (apply hasFDeriv_re_of_hasDerivAt; simp [complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2]; first | (left; linarith) | (right; linarith))
    | (apply hasFDeriv_im_of_hasDerivAt; simp [complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2]; first | (left; linarith) | (right; linarith))

theorem root_separation_and_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) :
    ‖complex_root_plus_u u‖ ≤ 2 * ‖complex_root_plus_u u - complex_root_minus_u u‖ ∧
    ‖complex_root_plus_u u‖ ≤ 2 * ‖complex_root_plus_u u - (real_root_a_u u : ℂ)‖ ∧
    ‖complex_root_minus_u u‖ ≤ 2 * ‖complex_root_minus_u u - (real_root_a_u u : ℂ)‖ ∧
    -1 / 4 ≤ real_root_a_u u ∧ real_root_a_u u ≤ 0 ∧ real_root_b_u u ≤ -1 / 2 ∧
    0 ≤ 2 * u ∧ 2 * u ≤ 1 / 4 := by
  have corollary_Q : 0 ≤ sqrt_three_u_minus_four_u_sq u := Real.sqrt_nonneg _
  have hb2 : sqrt_three_u_minus_four_u_sq u ^ 2 = 3 * u - 4 * u ^ 2 := Real.sq_sqrt (by nlinarith)
  have h2u : 2 * u ≤ sqrt_three_u_minus_four_u_sq u := (Real.le_sqrt (by linarith) (by nlinarith)).2 (by nlinarith)
  have quadratic_form_real_part_nonnegativity : 0 ≤ sqrt_discriminant_u u := Real.sqrt_nonneg _
  have hn2 : sqrt_discriminant_u u ^ 2 = (1 - 2 * u) ^ 2 - u := Real.sq_sqrt (by nlinarith)
  have hna : sqrt_discriminant_u u ≤ 1 - 2 * u := by nlinarith
  have hnb : 3 / 4 - 2 * u ≤ sqrt_discriminant_u u := by nlinarith
  have hA : ‖complex_root_plus_u u‖ ≤ 2 * sqrt_three_u_minus_four_u_sq u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [complex_root_plus_u]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg corollary_Q]; linarith
  have hB : ‖complex_root_minus_u u‖ ≤ 2 * sqrt_three_u_minus_four_u_sq u := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    simp only [complex_root_minus_u]
    rw [abs_of_nonneg (by linarith), abs_neg, abs_of_nonneg corollary_Q]; linarith
  have hAB : 2 * sqrt_three_u_minus_four_u_sq u ≤ ‖complex_root_plus_u u - complex_root_minus_u u‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, complex_root_plus_u, complex_root_minus_u]
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; linarith
  have hAC : sqrt_three_u_minus_four_u_sq u ≤ ‖complex_root_plus_u u - (real_root_a_u u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, complex_root_plus_u, Complex.ofReal_im, sub_zero]
    exact le_abs_self _
  have hBC : sqrt_three_u_minus_four_u_sq u ≤ ‖complex_root_minus_u u - (real_root_a_u u : ℂ)‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.sub_im, complex_root_minus_u, Complex.ofReal_im, sub_zero, abs_neg]
    exact le_abs_self _
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, by linarith, by linarith⟩
  · simp only [real_root_a_u]; linarith
  · simp only [real_root_a_u]; linarith
  · simp only [real_root_b_u]; linarith

theorem min_dist_sum_nonneg (u : ℝ) (x W : ℂ) : 0 ≤ min_pairwise_distance_sum u x W :=
  Finset.sum_nonneg fun _ _ => real_weight_nonneg _

theorem norm_ratio_upper_bound {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 200) {W : ℂ}
    (h1 : W ≠ complex_one_half_plus_sqrt2_over_2) (h2 : W ≠ complex_one_half_minus_sqrt2_over_2) (ha : W ≠ complex_root_plus_u u)
    (hb : W ≠ complex_root_minus_u u) (hc : W ≠ (real_root_a_u u : ℂ)) (hd : W ≠ (real_root_b_u u : ℂ)) :
    ‖W‖ ^ 2 / (4 * ((‖W - complex_one_half_plus_sqrt2_over_2‖ * ‖W - complex_one_half_minus_sqrt2_over_2‖) *
      (‖W - complex_root_plus_u u‖ * ‖W - complex_root_minus_u u‖) *
      (‖W - (real_root_a_u u : ℂ)‖ * ‖W - (real_root_b_u u : ℂ)‖))) ≤
    18432 * (min_pairwise_distance_sum u (complex_root_plus_u u) W + min_pairwise_distance_sum u (complex_root_minus_u u) W +
      min_pairwise_distance_sum u (real_root_a_u u) W) := by
  obtain ⟨hab, hac, hbc, hc1, norm_inv_two_complex_le_one, moller_column_decomposition, hr1, norm_inv_two_real_le_one⟩ := root_separation_and_bounds hu0 hu1
  have valuation_bounds := three_point_norm_bound (K := 2) (by norm_num) ha hb hc hab hac hbc
  have four : ∀ x : ℂ, -1 / 4 ≤ x.re → x.re ≤ 1 / 4 → W ≠ x →
      ∏ i, 1 / ‖W - ![x, complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2, (real_root_b_u u : ℂ)] i‖ ≤
        (4 / (1 / 4)) ^ 3 * min_pairwise_distance_sum u x W := by
    intro x hx1 hx2 hx
    refine product_reciprocal_bound _ (by norm_num) (by norm_num)
      (pairwise_distance_lower_bound_mordell_heights_and_laurent_derivatives x _ hx1 hx2 moller_column_decomposition) ?_
    intro i; fin_cases i <;> simpa
  have pair_nb_condition := four (complex_root_plus_u u) (by simp [complex_root_plus_u]; linarith)
    (by simp [complex_root_plus_u]; linarith) ha
  have galois_lattice_torsion := four (complex_root_minus_u u) (by simp [complex_root_minus_u]; linarith)
    (by simp [complex_root_minus_u]; linarith) hb
  have type_d := four (real_root_a_u u) (by simp; linarith) (by simp; linarith) hc
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at pair_nb_condition galois_lattice_torsion type_d
  have spectral_height_and_semilinear_maps : 0 ≤ min_pairwise_distance_sum u (complex_root_plus_u u) W :=
    Finset.sum_nonneg fun j _ => real_weight_nonneg _
  have index_type_sum_product : 0 ≤ min_pairwise_distance_sum u (complex_root_minus_u u) W :=
    Finset.sum_nonneg fun j _ => real_weight_nonneg _
  have Sc : 0 ≤ min_pairwise_distance_sum u (real_root_a_u u) W :=
    Finset.sum_nonneg fun j _ => real_weight_nonneg _
  have n1 : 0 < ‖W - complex_one_half_plus_sqrt2_over_2‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have shift_two_2 : 0 < ‖W - complex_one_half_minus_sqrt2_over_2‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
  have le_add_dup : 0 < ‖W - complex_root_plus_u u‖ := norm_pos_iff.2 (sub_ne_zero.2 ha)
  have nb : 0 < ‖W - complex_root_minus_u u‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
  have implies_E : 0 < ‖W - (real_root_a_u u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hc)
  have nd : 0 < ‖W - (real_root_b_u u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hd)
  calc ‖W‖ ^ 2 / (4 * ((‖W - complex_one_half_plus_sqrt2_over_2‖ * ‖W - complex_one_half_minus_sqrt2_over_2‖) *
        (‖W - complex_root_plus_u u‖ * ‖W - complex_root_minus_u u‖) *
        (‖W - (real_root_a_u u : ℂ)‖ * ‖W - (real_root_b_u u : ℂ)‖)))
      = ‖W‖ ^ 2 / (‖W - complex_root_plus_u u‖ * ‖W - complex_root_minus_u u‖ * ‖W - (real_root_a_u u : ℂ)‖) *
        (1 / (4 * (‖W - complex_one_half_plus_sqrt2_over_2‖ * ‖W - complex_one_half_minus_sqrt2_over_2‖ * ‖W - (real_root_b_u u : ℂ)‖))) := by
        field_simp
    _ ≤ ((2 + 1) ^ 2 * (1 / ‖W - complex_root_plus_u u‖ + 1 / ‖W - complex_root_minus_u u‖ +
          2 / ‖W - (real_root_a_u u : ℂ)‖)) *
        (1 / (4 * (‖W - complex_one_half_plus_sqrt2_over_2‖ * ‖W - complex_one_half_minus_sqrt2_over_2‖ * ‖W - (real_root_b_u u : ℂ)‖))) :=
        mul_le_mul_of_nonneg_right valuation_bounds (by positivity)
    _ = (9 / 4) * (1 / ‖W - complex_root_plus_u u‖ * (1 / ‖W - complex_one_half_plus_sqrt2_over_2‖) *
          (1 / ‖W - complex_one_half_minus_sqrt2_over_2‖) * (1 / ‖W - (real_root_b_u u : ℂ)‖) +
        1 / ‖W - complex_root_minus_u u‖ * (1 / ‖W - complex_one_half_plus_sqrt2_over_2‖) *
          (1 / ‖W - complex_one_half_minus_sqrt2_over_2‖) * (1 / ‖W - (real_root_b_u u : ℂ)‖) +
        2 * (1 / ‖W - (real_root_a_u u : ℂ)‖ * (1 / ‖W - complex_one_half_plus_sqrt2_over_2‖) *
          (1 / ‖W - complex_one_half_minus_sqrt2_over_2‖) * (1 / ‖W - (real_root_b_u u : ℂ)‖))) := by
        field_simp
        ring
    _ ≤ 18432 * (min_pairwise_distance_sum u (complex_root_plus_u u) W + min_pairwise_distance_sum u (complex_root_minus_u u) W +
        min_pairwise_distance_sum u (real_root_a_u u) W) := by
        norm_num at pair_nb_condition galois_lattice_torsion type_d ⊢
        nlinarith

theorem ennreal_weight_function_measurable : Measurable ennreal_weight_function := by
  unfold ennreal_weight_function; fun_prop

theorem shift_identity_mordell_heights_and_laurent_derivatives (z q : ℂ) :
    ennreal_weight_function (z - (1 - q)) = ENNReal.ofReal (real_weight_function_mordell_heights_and_laurent_derivatives ((1 - z) - q)) := by
  unfold ennreal_weight_function real_weight_function_mordell_heights_and_laurent_derivatives
  rw [show z - (1 - q) = -((1 - z) - q) by ring, norm_neg]

theorem integral_sum_shift_eq_four_times_integral (P : Fin 4 → ℂ) :
    ∫⁻ z, ∑ j, ennreal_weight_function (z - (1 - P j)) = 4 * ∫⁻ u, ennreal_weight_function u := by
  rw [lintegral_finsetSum (f := fun j z => ennreal_weight_function (z - (1 - P j))) _
    (fun j _ => ennreal_weight_function_measurable.comp (measurable_sub_const _))]
  simp only [lintegral_sub_right_eq_self ennreal_weight_function]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem sum_shift_equals_enreal_of_real (u : ℝ) (x z : ℂ) :
    ∑ j, ennreal_weight_function (z - (1 - ![x, complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2, (real_root_b_u u : ℂ)] j)) =
      ENNReal.ofReal (min_pairwise_distance_sum u x (1 - z)) := by
  rw [min_pairwise_distance_sum, ENNReal.ofReal_sum_of_nonneg (fun j _ => real_weight_nonneg _)]
  simp only [shift_identity_mordell_heights_and_laurent_derivatives]

theorem asymptotic_degree_bound_holds : asymptotic_degree_bound := by
  obtain ⟨κ, h_nonneg_expression, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ ∫⁻ u, ennreal_weight_function u = ENNReal.ofReal κ :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal weight_function_integrable_mordell_heights_and_laurent_derivatives.ne).symm⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (884736 * κ)
  refine ⟨n + 1, 200, by omega, fun t ht => ?_⟩
  have ht' : (200 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / ((t : ℝ) + 1) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 / 200 := by
    rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hfin : ({1 - complex_one_half_plus_sqrt2_over_2, 1 - complex_one_half_minus_sqrt2_over_2, 1 - complex_root_plus_u u, 1 - complex_root_minus_u u,
      1 - (real_root_a_u u : ℂ), 1 - (real_root_b_u u : ℂ)} : Set ℂ).Finite := Set.toFinite _
  have hae := measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero (volume : Measure ℂ))
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key : ∀ᵐ z ∂(volume : Measure ℂ),
      ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 / ‖(combined_field_map (t : ℂ)).eval z‖ₑ ≤
      ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, ennreal_weight_function (z - (1 - ![complex_root_plus_u u, complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2,
            (real_root_b_u u : ℂ)] j)) +
         ∑ j, ennreal_weight_function (z - (1 - ![complex_root_minus_u u, complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2,
            (real_root_b_u u : ℂ)] j)) +
         ∑ j, ennreal_weight_function (z - (1 - ![(real_root_a_u u : ℂ), complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2,
            (real_root_b_u u : ℂ)] j))) := by
    filter_upwards [hae] with z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    obtain ⟨derivation_pair_in_closure, total_scale, complex_norm_bound, map_to_V, zc, level_c_preservation⟩ := hz
    have period_matrix_col0 : 1 - z ≠ complex_one_half_plus_sqrt2_over_2 := fun h => derivation_pair_in_closure (by rw [← h]; ring)
    have between_points_inequality : 1 - z ≠ complex_one_half_minus_sqrt2_over_2 := fun h => total_scale (by rw [← h]; ring)
    have q_coeff_base : 1 - z ≠ complex_root_plus_u u := fun h => complex_norm_bound (by rw [← h]; ring)
    have bound_n_H : 1 - z ≠ complex_root_minus_u u := fun h => map_to_V (by rw [← h]; ring)
    have omega_matrix_def : 1 - z ≠ (real_root_a_u u : ℂ) := fun h => zc (by rw [← h]; ring)
    have wd : 1 - z ≠ (real_root_b_u u : ℂ) := fun h => level_c_preservation (by rw [← h]; ring)
    have R := norm_ratio_upper_bound hu0 hu1 period_matrix_col0 between_points_inequality q_coeff_base bound_n_H omega_matrix_def wd
    have e := eval_poly_factorization ht (1 - z)
    rw [sub_sub_cancel, ← hu] at e
    rw [sum_shift_equals_enreal_of_real, sum_shift_equals_enreal_of_real, sum_shift_equals_enreal_of_real,
      ← ENNReal.ofReal_add (min_dist_sum_nonneg _ _ _) (min_dist_sum_nonneg _ _ _),
      ← ENNReal.ofReal_add (add_nonneg (min_dist_sum_nonneg _ _ _) (min_dist_sum_nonneg _ _ _))
        (min_dist_sum_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity), e, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    have n1 : 0 < ‖1 - z - complex_one_half_plus_sqrt2_over_2‖ := norm_pos_iff.2 (sub_ne_zero.2 period_matrix_col0)
    have shift_two_2 : 0 < ‖1 - z - complex_one_half_minus_sqrt2_over_2‖ := norm_pos_iff.2 (sub_ne_zero.2 between_points_inequality)
    have le_add_dup : 0 < ‖1 - z - complex_root_plus_u u‖ := norm_pos_iff.2 (sub_ne_zero.2 q_coeff_base)
    have nb : 0 < ‖1 - z - complex_root_minus_u u‖ := norm_pos_iff.2 (sub_ne_zero.2 bound_n_H)
    have implies_E : 0 < ‖1 - z - (real_root_a_u u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 omega_matrix_def)
    have nd : 0 < ‖1 - z - (real_root_b_u u : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 wd)
    have alternative_bound_from_bundle_holds : ‖(t : ℂ) + 1‖ = (t : ℝ) + 1 := by
      rw [show (t : ℂ) + 1 = ((t + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast; ring
    have hpz : ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ =
        (t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖ := by
      simp only [eval_mul, eval_C, eval_sub, eval_X, eval_one, norm_mul, norm_div,
        Complex.norm_natCast]
      rw [norm_sub_rev z 1]; push_cast; ring
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [← ENNReal.ofReal_div_of_pos (by
      simp only [norm_mul, norm_pow, alternative_bound_from_bundle_holds, h4]
      exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity) (by norm_num)) (mul_pos n1 shift_two_2))
        (mul_pos le_add_dup nb)) (mul_pos implies_E nd))]
    apply ENNReal.ofReal_le_ofReal
    rw [hpz]
    simp only [norm_mul, norm_pow, alternative_bound_from_bundle_holds, h4]
    have hT : ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; nlinarith
    calc ((t : ℝ) / ((n : ℝ) + 1) * ‖1 - z‖) ^ 2 / (((t : ℝ) + 1) ^ 2 * 4 *
          (‖1 - z - complex_one_half_plus_sqrt2_over_2‖ * ‖1 - z - complex_one_half_minus_sqrt2_over_2‖) *
          (‖1 - z - complex_root_plus_u u‖ * ‖1 - z - complex_root_minus_u u‖) *
          (‖1 - z - (real_root_a_u u : ℂ)‖ * ‖1 - z - (real_root_b_u u : ℂ)‖))
        = ((t : ℝ) / ((t : ℝ) + 1)) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) *
          (‖1 - z‖ ^ 2 / (4 * ((‖1 - z - complex_one_half_plus_sqrt2_over_2‖ * ‖1 - z - complex_one_half_minus_sqrt2_over_2‖) *
          (‖1 - z - complex_root_plus_u u‖ * ‖1 - z - complex_root_minus_u u‖) *
          (‖1 - z - (real_root_a_u u : ℂ)‖ * ‖1 - z - (real_root_b_u u : ℂ)‖)))) := by
          field_simp
      _ ≤ 1 * (1 / ((n : ℝ) + 1) ^ 2) *
          (18432 * (min_pairwise_distance_sum u (complex_root_plus_u u) (1 - z) +
            min_pairwise_distance_sum u (complex_root_minus_u u) (1 - z) +
            min_pairwise_distance_sum u (real_root_a_u u) (1 - z))) := by
          gcongr
      _ = 18432 / ((n : ℝ) + 1) ^ 2 * (min_pairwise_distance_sum u (complex_root_plus_u u) (1 - z) +
            min_pairwise_distance_sum u (complex_root_minus_u u) (1 - z) +
            min_pairwise_distance_sum u (real_root_a_u u) (1 - z)) := by ring
  have hmeas : ∀ x : ℂ, Measurable fun z : ℂ =>
      ∑ j, ennreal_weight_function (z - (1 - ![x, complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2, (real_root_b_u u : ℂ)] j)) :=
    fun x => Finset.measurable_sum _ fun j _ => ennreal_weight_function_measurable.comp (measurable_id.sub_const _)
  unfold top_val
  calc 4 * ∫⁻ z, ‖(C ((t : ℂ) / ((n + 1 : ℕ) : ℂ)) * (X - 1)).eval z‖ₑ ^ 2 /
        ‖(combined_field_map (t : ℂ)).eval z‖ₑ
      ≤ 4 * ∫⁻ z, ENNReal.ofReal (18432 / ((n : ℝ) + 1) ^ 2) *
        (∑ j, ennreal_weight_function (z - (1 - ![complex_root_plus_u u, complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2,
            (real_root_b_u u : ℂ)] j)) +
         ∑ j, ennreal_weight_function (z - (1 - ![complex_root_minus_u u, complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2,
            (real_root_b_u u : ℂ)] j)) +
         ∑ j, ennreal_weight_function (z - (1 - ![(real_root_a_u u : ℂ), complex_one_half_plus_sqrt2_over_2, complex_one_half_minus_sqrt2_over_2,
            (real_root_b_u u : ℂ)] j))) := by
        gcongr 4 * ?_
        exact lintegral_mono_ae key
    _ = ENNReal.ofReal (4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 *
          κ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ (hmeas _),
          lintegral_add_right _ (hmeas _), integral_sum_shift_eq_four_times_integral, integral_sum_shift_eq_four_times_integral, integral_sum_shift_eq_four_times_integral, hκ,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        rw [show 4 * (18432 / ((n : ℝ) + 1) ^ 2) * 12 * κ =
          884736 * κ / ((n : ℝ) + 1) ^ 2 by ring,
          div_le_one (by positivity)]
        nlinarith
    _ = 1 := ENNReal.ofReal_one

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

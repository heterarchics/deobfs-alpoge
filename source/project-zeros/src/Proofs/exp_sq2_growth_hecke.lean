import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.l_function_growth_bounds
import Proofs.gamma_function_norm_bounds
import Proofs.polynomial_growth_strip
import Proofs.l_function_half_plane

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

variable {K : Type*} [Field K] [NumberField K]

private def has_exp_sq2_growth (g : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ 2)

private lemma exp_sq2_growth_constant_nonneg (g : ℂ → ℂ) (C : ℝ) (h : ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ 2)) :
    0 ≤ C := by
  have h0 := h 0
  rw [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one] at h0
  exact (norm_nonneg _).trans h0

private lemma exp_sq2_growth_mul (g h : ℂ → ℂ) (hg : has_exp_sq2_growth g) (hh : has_exp_sq2_growth h) : has_exp_sq2_growth (fun s => g s * h s) := by
  obtain ⟨C₁, h₁⟩ := hg
  obtain ⟨C₂, h₂⟩ := hh
  have c1 := exp_sq2_growth_constant_nonneg g C₁ h₁
  have c2 := exp_sq2_growth_constant_nonneg h C₂ h₂
  refine ⟨C₁ * C₂ + C₁ + C₂, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
  have h_pow_le_34 : 0 ≤ C₁ * C₂ := mul_nonneg c1 c2
  calc ‖g s * h s‖ = ‖g s‖ * ‖h s‖ := norm_mul _ _
    _ ≤ (C₁ * Real.exp (C₁ * ‖s‖ ^ 2)) * (C₂ * Real.exp (C₂ * ‖s‖ ^ 2)) :=
        mul_le_mul (h₁ s) (h₂ s) (norm_nonneg _) (mul_nonneg c1 (Real.exp_pos _).le)
    _ = (C₁ * C₂) * Real.exp ((C₁ + C₂) * ‖s‖ ^ 2) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ (C₁ * C₂ + C₁ + C₂) * Real.exp ((C₁ * C₂ + C₁ + C₂) * ‖s‖ ^ 2) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
          (Real.exp_pos _).le (by linarith)

private lemma exp_sq2_growth_const_one : has_exp_sq2_growth (fun _ => 1) :=
  ⟨1, fun s => by rw [norm_one, one_mul, one_mul]; exact Real.one_le_exp (by positivity)⟩

private lemma exp_sq2_growth_pow (g : ℂ → ℂ) (hg : has_exp_sq2_growth g) (n : ℕ) : has_exp_sq2_growth (fun s => g s ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using exp_sq2_growth_const_one
  | succ n ih => simpa only [pow_succ] using exp_sq2_growth_mul _ _ ih hg

private lemma exp_sq2_growth_shift (g : ℂ → ℂ) (hg : has_exp_sq2_growth g) : has_exp_sq2_growth (fun s => g (s + 1)) := by
  obtain ⟨C, hC⟩ := hg
  have c0 := exp_sq2_growth_constant_nonneg g C hC
  have e0 : 0 ≤ C * Real.exp (2 * C) := mul_nonneg c0 (Real.exp_pos _).le
  refine ⟨C * Real.exp (2 * C) + 2 * C, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
  have h1 : ‖s + 1‖ ^ 2 ≤ 2 * ‖s‖ ^ 2 + 2 := by
    have h2 := norm_add_le s 1
    rw [norm_one] at h2
    calc ‖s + 1‖ ^ 2 ≤ (‖s‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ 2 * ‖s‖ ^ 2 + 2 := by nlinarith [sq_nonneg (‖s‖ - 1)]
  calc ‖g (s + 1)‖ ≤ C * Real.exp (C * ‖s + 1‖ ^ 2) := hC _
    _ ≤ C * Real.exp (C * (2 * ‖s‖ ^ 2 + 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 c0)) c0
    _ = (C * Real.exp (2 * C)) * Real.exp ((2 * C) * ‖s‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (C * Real.exp (2 * C) + 2 * C) * Real.exp ((C * Real.exp (2 * C) + 2 * C) * ‖s‖ ^ 2) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
          (Real.exp_pos _).le (by linarith)

private lemma exp_half_power_implies_exp_sq2_growth (g : ℂ → ℂ) (C : ℝ)
    (h : ∀ s : ℂ, ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) : has_exp_sq2_growth g := by
  have c0 : 0 ≤ C := by
    have h0 := h 0
    rw [norm_zero, Real.zero_rpow (by norm_num), mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have e0 : 0 ≤ C * Real.exp C := mul_nonneg c0 (Real.exp_pos _).le
  refine ⟨C * Real.exp C + C, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
  have h1 : ‖s‖ ^ (3 / 2 : ℝ) ≤ 1 + ‖s‖ ^ 2 := by
    rcases le_total ‖s‖ 1 with hs | hs
    · have := Real.rpow_le_one (norm_nonneg s) hs (by norm_num : (0 : ℝ) ≤ 3 / 2)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (3 / 2 : ℝ) ≤ 2)
      rw [Real.rpow_two] at this
      linarith
  calc ‖g s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := h s
    _ ≤ C * Real.exp (C * (1 + ‖s‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 c0)) c0
    _ = (C * Real.exp C) * Real.exp (C * ‖s‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (C * Real.exp C + C) * Real.exp ((C * Real.exp C + C) * ‖s‖ ^ 2) :=
        mul_le_mul (by linarith)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx))
          (Real.exp_pos _).le (by linarith)

theorem hecke_L_function_polynomial_growth_bound (c : HeckeCharacter K) : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.LSeries_2 s) ∧
    ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B := by
  obtain ⟨ξ, h_diff_at, hξ, -, h_poly_coeff_nonneg, ⟨C₁, hgr⟩, ⟨C₂, N, has_deriv_at_smul_single⟩⟩ := completed_L_function_properties c
  set r := nrRealPlaces K - c.real_infinite_places.card with hr
  set a := c.real_infinite_places.card with ha
  set q := nrComplexPlaces K with hq
  have hinv : ∀ s : ℂ, (c.GammaFactors s)⁻¹ =
      (Gammaℝ s)⁻¹ ^ r * (Gammaℝ (s + 1))⁻¹ ^ a * (Gammaℂ s)⁻¹ ^ q := by
    intro s
    rw [HeckeCharacter.GammaFactors, mul_inv, mul_inv, inv_pow, inv_pow, inv_pow]
  have h_has_fderiv_2 : Differentiable ℂ fun s : ℂ => (Gammaℝ s)⁻¹ := differentiable_Gammaℝ_inv
  have h_gamma_diff : Differentiable ℂ fun s : ℂ => (Gammaℝ (s + 1))⁻¹ :=
    h_has_fderiv_2.comp (differentiable_id.add_const 1)
  have h_complexity_eq : ∀ s : ℂ, (Gammaℂ s)⁻¹ = (Gammaℝ s)⁻¹ * (Gammaℝ (s + 1))⁻¹ := by
    intro s
    rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
  have h_finrank_bound_3 : Differentiable ℂ fun s : ℂ => (Gammaℂ s)⁻¹ := by
    simp only [h_complexity_eq]
    exact h_has_fderiv_2.mul h_gamma_diff
  have h_diff : Differentiable ℂ fun s : ℂ => (c.GammaFactors s)⁻¹ := by
    simp only [hinv]
    exact ((h_has_fderiv_2.pow r).mul (h_gamma_diff.pow a)).mul (h_finrank_bound_3.pow q)
  have hgne : ∀ s : ℂ, 0 < s.re → c.GammaFactors s ≠ 0 := by
    intro s hs
    have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
    have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have h3 : Gammaℂ s ≠ 0 := by rw [← Gammaℝ_mul_Gammaℝ_add_one]; exact mul_ne_zero h1 h2
    rw [HeckeCharacter.GammaFactors]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)
  set G : ℂ → ℂ := fun s => ξ s * (c.GammaFactors s)⁻¹ with hG
  have h_log_height_bound_8 : Differentiable ℂ G := h_diff_at.mul h_diff
  have h_min_spec : G 0 = 0 := by
    have r_nonneg : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
    have valuation_compat_3 : Gammaℂ 0 = 0 := by rw [← Gammaℝ_mul_Gammaℝ_add_one, r_nonneg, zero_mul]
    by_cases hrq : r = 0 ∧ q = 0
    · have hrank := card_add_two_mul_card_eq_rank (K := K)
      have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
      have hle : nrRealPlaces K ≤ a := Nat.sub_eq_zero_iff_le.mp hrq.1
      have kernel_nonzero_2 : c.real_infinite_places.Nonempty := by
        rw [← Finset.card_pos]
        rw [← hq, hrq.2] at hrank
        omega
      simp only [hG, h_poly_coeff_nonneg kernel_nonzero_2, zero_mul]
    · have hz : c.GammaFactors 0 = 0 := by
        rw [HeckeCharacter.GammaFactors, r_nonneg, valuation_compat_3]
        rcases not_and_or.mp hrq with h | h
        · rw [← hr, zero_pow h, zero_mul, zero_mul]
        · rw [← hq, zero_pow h, mul_zero]
      simp only [hG, hz, inv_zero, mul_zero]
  obtain ⟨f, hfd, hf⟩ := divisibility_by_s_of_differentiable h_log_height_bound_8 h_min_spec
  have hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.LSeries_2 s := by
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hs
      linarith
    have hgs := hgne s (by linarith)
    have h1 := hf s
    simp only [hG, hξ s hs] at h1
    apply mul_left_cancel₀ hs0
    rw [h1]
    field_simp
  have g_iterate_bound : has_exp_sq2_growth G := by
    have h_in_support : has_exp_sq2_growth ξ := exp_half_power_implies_exp_sq2_growth ξ C₁ hgr
    have hR : has_exp_sq2_growth fun s : ℂ => (Gammaℝ s)⁻¹ := real_gamma_inverse_absorbed_bound
    have h_divisibility_2 : has_exp_sq2_growth fun s : ℂ => (Gammaℂ s)⁻¹ := complex_gamma_inverse_absorbed_bound
    have hP : has_exp_sq2_growth fun s : ℂ => (Gammaℝ s)⁻¹ ^ r * (Gammaℝ (s + 1))⁻¹ ^ a * (Gammaℂ s)⁻¹ ^ q :=
      exp_sq2_growth_mul (fun s : ℂ => (Gammaℝ s)⁻¹ ^ r * (Gammaℝ (s + 1))⁻¹ ^ a) (fun s : ℂ => (Gammaℂ s)⁻¹ ^ q)
        (exp_sq2_growth_mul (fun s : ℂ => (Gammaℝ s)⁻¹ ^ r) (fun s : ℂ => (Gammaℝ (s + 1))⁻¹ ^ a)
          (exp_sq2_growth_pow _ hR r) (exp_sq2_growth_pow (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) (exp_sq2_growth_shift _ hR) a))
        (exp_sq2_growth_pow _ h_divisibility_2 q)
    have hP' : has_exp_sq2_growth fun s : ℂ => (c.GammaFactors s)⁻¹ := by simpa only [hinv] using hP
    exact exp_sq2_growth_mul ξ _ h_in_support hP'
  obtain ⟨shifted_distance_log_sum_bound, h_obtained_15⟩ := g_iterate_bound
  have cG := exp_sq2_growth_constant_nonneg G shifted_distance_log_sum_bound h_obtained_15
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hfd.continuous.continuousOn
  set C₀ := max shifted_distance_log_sum_bound M with hC₀
  have h_f_growth_bound : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 2 → ‖f s‖ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) := by
    intro s _ _
    have hx : 0 ≤ ‖s‖ ^ 2 := by positivity
    have c0 : 0 ≤ C₀ := le_trans cG (le_max_left _ _)
    rcases le_total ‖s‖ 1 with hs | hs
    · have h1 : ‖f s‖ ≤ M := hM s (by simpa using hs)
      calc ‖f s‖ ≤ M := h1
        _ ≤ C₀ := le_max_right _ _
        _ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) :=
            le_mul_of_one_le_right c0 (Real.one_le_exp (mul_nonneg c0 hx))
    · have h1 : ‖s‖ * ‖f s‖ = ‖G s‖ := by rw [← norm_mul, hf s]
      calc ‖f s‖ ≤ ‖s‖ * ‖f s‖ := le_mul_of_one_le_left (norm_nonneg _) hs
        _ = ‖G s‖ := h1
        _ ≤ shifted_distance_log_sum_bound * Real.exp (shifted_distance_log_sum_bound * ‖s‖ ^ 2) := h_obtained_15 s
        _ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ 2) :=
            mul_le_mul (le_max_left _ _)
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
              (Real.exp_pos _).le c0
  obtain ⟨C₃, nd_coeff_result⟩ := l_function_bounded_on_half_plane c
  set C₂' := max C₂ 0 with h_lambda
  set C₃' := max C₃ 0 with h_complexity_bound_6
  have c2 : 0 ≤ C₂' := le_max_right _ _
  have matrix_divisibility_implies_subspace_preservation : 0 ≤ C₃' := le_max_right _ _
  set C := 2 * C₂' + C₃' with hC
  have house_pow_le_pow_house : ∀ s : ℂ, (1 + ‖s‖) ^ N ≤ (1 + ‖s‖) ^ (N + 1) := fun s =>
    pow_le_pow_right₀ (by linarith [norm_nonneg s]) (Nat.le_succ N)
  have h_p_nonneg : ∀ s : ℂ, 0 ≤ (1 + ‖s‖) ^ (N + 1) := fun s => by positivity
  have ha' : ∀ s : ℂ, s.re = -1 / 2 → ‖f s‖ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
    intro s hs
    have pfaffian_as_determinant_of_submatrix : 1 / 2 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s
      rw [hs] at this
      norm_num at this
      linarith
    have h1 : ‖s‖ * ‖f s‖ = ‖ξ s‖ * ‖c.GammaFactors s‖⁻¹ := by
      rw [← norm_mul, hf s, hG, norm_mul, norm_inv]
    have hxi : ‖ξ s‖ ≤ C₂' * (1 + ‖s‖) ^ N * ‖c.GammaFactors s‖ := by
      calc ‖ξ s‖ ≤ C₂ * (1 + ‖s‖) ^ N * ‖c.GammaFactors s‖ := has_deriv_at_smul_single s hs
        _ = C₂ * ((1 + ‖s‖) ^ N * ‖c.GammaFactors s‖) := by ring
        _ ≤ C₂' * ((1 + ‖s‖) ^ N * ‖c.GammaFactors s‖) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = C₂' * (1 + ‖s‖) ^ N * ‖c.GammaFactors s‖ := by ring
    have house_one_le_one_house_function_and_theta_polynomials : ‖c.GammaFactors s‖ * ‖c.GammaFactors s‖⁻¹ ≤ 1 := by
      rcases eq_or_ne ‖c.GammaFactors s‖ 0 with h | h
      · rw [h, zero_mul]; exact zero_le_one
      · rw [mul_inv_cancel₀ h]
    have hQ : 0 ≤ C₂' * (1 + ‖s‖) ^ N := by positivity
    have h2 : ‖s‖ * ‖f s‖ ≤ C₂' * (1 + ‖s‖) ^ N := by
      rw [h1]
      calc ‖ξ s‖ * ‖c.GammaFactors s‖⁻¹
          ≤ C₂' * (1 + ‖s‖) ^ N * ‖c.GammaFactors s‖ * ‖c.GammaFactors s‖⁻¹ :=
            mul_le_mul_of_nonneg_right hxi (inv_nonneg.mpr (norm_nonneg _))
        _ = C₂' * (1 + ‖s‖) ^ N * (‖c.GammaFactors s‖ * ‖c.GammaFactors s‖⁻¹) := by ring
        _ ≤ C₂' * (1 + ‖s‖) ^ N * 1 := mul_le_mul_of_nonneg_left house_one_le_one_house_function_and_theta_polynomials hQ
        _ = C₂' * (1 + ‖s‖) ^ N := mul_one _
    have h3 : ‖f s‖ ≤ 2 * (C₂' * (1 + ‖s‖) ^ N) := by nlinarith [norm_nonneg (f s)]
    calc ‖f s‖ ≤ 2 * (C₂' * (1 + ‖s‖) ^ N) := h3
      _ ≤ 2 * (C₂' * (1 + ‖s‖) ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (house_pow_le_pow_house s) c2) (by norm_num)
      _ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
          rw [hC]; nlinarith [h_p_nonneg s, mul_nonneg matrix_divisibility_implies_subspace_preservation (h_p_nonneg s)]
  have hb' : ∀ s : ℂ, 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
    intro s hs
    have hL : ‖c.LSeries_2 s‖ ≤ C₃' := (nd_coeff_result s hs).trans (le_max_left _ _)
    have hs1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by
      have := norm_sub_le s 1
      rw [norm_one] at this
      linarith
    have homogeneous_component_id : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ (N + 1) :=
      le_self_pow₀ (by linarith [norm_nonneg s]) (Nat.succ_ne_zero N)
    rw [hfeq s (by linarith), norm_mul]
    calc ‖s - 1‖ * ‖c.LSeries_2 s‖ ≤ (1 + ‖s‖) * C₃' :=
          mul_le_mul hs1 hL (norm_nonneg _) (by linarith [norm_nonneg s])
      _ ≤ (1 + ‖s‖) ^ (N + 1) * C₃' := mul_le_mul_of_nonneg_right homogeneous_component_id matrix_divisibility_implies_subspace_preservation
      _ ≤ C * (1 + ‖s‖) ^ (N + 1) := by
          rw [hC]; nlinarith [h_p_nonneg s, mul_nonneg c2 (h_p_nonneg s)]
  obtain ⟨C', hC'⟩ := polynomial_growth_on_strip hfd (by norm_num : (-1 / 2 : ℝ) < 2) h_f_growth_bound ha' hb'
  refine ⟨f, hfd, hfeq, C', ((N + 1 : ℕ) : ℝ), fun s hs => ?_⟩
  rw [Real.rpow_natCast]
  exact hC' s hs

end mellin_transform_zeta

end invariant_function_structure

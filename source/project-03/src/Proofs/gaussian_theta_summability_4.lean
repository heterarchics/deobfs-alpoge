module
public import Proofs.kahler_differential_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex MeasureTheory Real

private lemma posdef_lower_bound_exists {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ v : Fin g → ℝ, m * ∑ j, v j ^ 2 ≤ v ⬝ᵥ Y *ᵥ v := by
  have hQ : ∀ (t : ℝ) (v : Fin g → ℝ), (t • v) ⬝ᵥ Y *ᵥ (t • v) = t ^ 2 * (v ⬝ᵥ Y *ᵥ v) := by
    intro t v
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hcont : Continuous fun v : Fin g → ℝ => v ⬝ᵥ Y *ᵥ v := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hsum : ∀ v : Fin g → ℝ, ∑ j, v j ^ 2 ≤ (g + 1) * ‖v‖ ^ 2 := by
    intro v
    calc ∑ j, v j ^ 2 ≤ ∑ _j : Fin g, ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := norm_le_pi_norm v j
          rw [Real.norm_eq_abs] at h
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = g * ‖v‖ ^ 2 := by simp
      _ ≤ (g + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hmem : ∀ v : Fin g → ℝ, v ≠ 0 → ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    intro v boolean_component_weight
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr boolean_component_weight).ne']
  by_cases hs : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty
  · obtain ⟨w, hw, exists_orthogonal_nilpotent_element⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn hs
      hcont.continuousOn
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw
    have hpos : 0 < w ⬝ᵥ Y *ᵥ w := hY.dotProduct_mulVec_pos hw0
    refine ⟨(w ⬝ᵥ Y *ᵥ w) / (g + 1), by positivity, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | boolean_component_weight
    · simp
    have norm_sq_le_bound : 0 < ‖v‖ := norm_pos_iff.mpr boolean_component_weight
    have h1 := isMinOn_iff.mp exists_orthogonal_nilpotent_element _ (hmem v boolean_component_weight)
    have hv' : v ⬝ᵥ Y *ᵥ v = ‖v‖ ^ 2 * ((‖v‖⁻¹ • v) ⬝ᵥ Y *ᵥ (‖v‖⁻¹ • v)) := by
      rw [hQ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ norm_sq_le_bound.ne', one_pow, one_mul]
    calc (w ⬝ᵥ Y *ᵥ w) / (g + 1) * ∑ j, v j ^ 2
        ≤ (w ⬝ᵥ Y *ᵥ w) / (g + 1) * ((g + 1) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hsum v) (by positivity)
      _ = ‖v‖ ^ 2 * (w ⬝ᵥ Y *ᵥ w) := by field_simp
      _ ≤ ‖v‖ ^ 2 * ((‖v‖⁻¹ • v) ⬝ᵥ Y *ᵥ (‖v‖⁻¹ • v)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = v ⬝ᵥ Y *ᵥ v := hv'.symm
  · refine ⟨1, one_pos, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | boolean_component_weight
    · simp
    · exact absurd ⟨_, hmem v boolean_component_weight⟩ hs

private lemma summable_product_of_nonneg_seq : ∀ {g : ℕ} (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) →
    (∀ j, Summable (f j)) → Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, h0, hs => by
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    have h_prod_bound_2 := summable_product_of_nonneg_seq (fun j : Fin g => f j.succ) (fun j k => h0 _ _)
      (fun j => hs _)
    refine ((hs 0).mul_of_nonneg h_prod_bound_2 (fun k => h0 0 k)
      (fun n => Finset.prod_nonneg fun j _ => h0 _ _)).congr fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

private lemma gaussian_summable_over_integers {T : ℝ} (hT : 0 < T) (s : ℝ) :
    Summable fun k : ℤ => Real.exp (-π * (T * (k + s) ^ 2)) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound (T * |s|) hT 0).of_nonneg_of_le
    (fun k => (Real.exp_pos _).le) fun k => ?_
  rw [pow_zero, one_mul, Real.exp_le_exp, Int.cast_abs]
  have homomorphism_lift_via_surjection : -(|(k : ℝ)| * |s|) ≤ k * s := by
    rw [← abs_mul]
    exact neg_abs_le _
  have h1 : (k : ℝ) ^ 2 - 2 * |s| * |(k : ℝ)| ≤ (k + s) ^ 2 := by nlinarith [sq_nonneg s]
  have h2 := mul_le_mul_of_nonneg_left h1 hT.le
  nlinarith [Real.pi_pos]

private lemma imaginary_part_real_vector_complex_matrix {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (r : Fin g → ℝ) :
    ((fun j => (r j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (r j : ℂ)).im = r ⬝ᵥ τ.map Complex.im *ᵥ r := by
  simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

private lemma orthogonality_of_exponentials (k : ℤ) :
    ∫ x in Set.Ioc (0 : ℝ) 1, cexp (2 * π * I * k * x) = if k = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · simp [hk]
  · have hc : (2 * π * I * k : ℂ) ≠ 0 := by simp [hk, Real.pi_ne_zero, I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : (2 * π * I * k : ℂ) * ((1 : ℝ) : ℂ) = k * (2 * π * I) := by push_cast; ring
    rw [h1, exp_int_mul_two_pi_mul_I]
    simp

theorem nonvanishing_of_period_matrix_gaussian_theta_transformations_3 : nonvanishing_of_period_matrix_gaussian_theta_transformations_2 := by
  intro g M τ hτ c
  by_contra! h
  obtain ⟨a, b⟩ := c
  obtain ⟨m, hm, map_witt_vector_eq⟩ := posdef_lower_bound_exists hτ.2
  let u : (Fin g → ℤ) → Fin g → ℂ := fun n j => n j + ((a j : ℕ) : ℂ) / M
  let bM : Fin g → ℂ := fun j => ((b j : ℕ) : ℂ) / M
  let unit_valuation_one_implies_isometry : (Fin g → ℤ) → Fin g → ℝ := fun n j => n j + ((a j : ℕ) : ℝ) / M
  let single_element : Fin g → ℝ := fun j => ((b j : ℕ) : ℝ) / M
  let coef : (Fin g → ℤ) → ℂ := fun n =>
    cexp (π * I * (u n ⬝ᵥ τ *ᵥ u n) + 2 * π * I * (u n ⬝ᵥ bM))
  let F : (Fin g → ℤ) → (Fin g → ℝ) → ℂ := fun n x =>
    coef n * ∏ j, cexp (2 * π * I * n j * x j)
  have nonvanishing_on_closed_ball : ∀ n, u n = fun j => ((unit_valuation_one_implies_isometry n j : ℝ) : ℂ) := by
    intro n
    funext j
    simp [u, unit_valuation_one_implies_isometry]
  have commutator_in_r : bM = fun j => ((single_element j : ℝ) : ℂ) := by
    funext j
    simp [bM, single_element]
  have hnorm : ∀ n, ‖coef n‖ = Real.exp (-π * (unit_valuation_one_implies_isometry n ⬝ᵥ τ.map Complex.im *ᵥ unit_valuation_one_implies_isometry n)) := by
    intro n
    have h2 : ((fun j => (unit_valuation_one_implies_isometry n j : ℂ)) ⬝ᵥ fun j => (single_element j : ℂ)) = ((unit_valuation_one_implies_isometry n ⬝ᵥ single_element : ℝ) : ℂ) := by
      simp [dotProduct]
    simp only [coef, Complex.norm_exp]
    rw [nonvanishing_on_closed_ball n, commutator_in_r, h2]
    simp [Complex.mul_re, imaginary_part_real_vector_complex_matrix]
  have hsum : Summable fun n => ‖coef n‖ := by
    refine (summable_product_of_nonneg_seq (fun j k => Real.exp (-π * (m * (k + ((a j : ℕ) : ℝ) / M) ^ 2)))
      (fun j k => (Real.exp_pos _).le) (fun j => gaussian_summable_over_integers hm _)).of_nonneg_of_le
      (fun n => norm_nonneg _) fun n => ?_
    rw [hnorm, ← Real.exp_sum, Real.exp_le_exp]
    have := map_witt_vector_eq (unit_valuation_one_implies_isometry n)
    have hs : ∑ j, -π * (m * ((n j : ℝ) + ((a j : ℕ) : ℝ) / M) ^ 2) =
        -π * (m * ∑ j, unit_valuation_one_implies_isometry n j ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hs]
    nlinarith [Real.pi_pos]
  have h_norm_eq_coef_norm : ∀ n x, ‖F n x‖ = ‖coef n‖ := by
    intro n x
    simp only [F, norm_mul, norm_prod, Complex.norm_exp]
    simp [Complex.mul_re]
  have hF : ∀ x : Fin g → ℝ, ∑' n, F n x = 0 := by
    intro x
    have key : ∀ n, F n x = cexp (-(2 * π * I * ∑ j, ((a j : ℕ) : ℂ) / M * x j)) *
        cexp (π * I * (u n ⬝ᵥ τ *ᵥ u n) +
          2 * π * I * (u n ⬝ᵥ fun j => (x j : ℂ) + ((b j : ℕ) : ℂ) / M)) := by
      intro n
      simp only [F, coef]
      rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hsplit : (u n ⬝ᵥ fun j => (x j : ℂ) + ((b j : ℕ) : ℂ) / M) =
          u n ⬝ᵥ bM + ∑ j, (n j : ℂ) * x j + ∑ j, ((a j : ℕ) : ℂ) / M * x j := by
        simp only [dotProduct, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [u, bM]
        ring
      have hmul : ∑ j, 2 * π * I * (n j : ℂ) * x j = 2 * π * I * ∑ j, (n j : ℂ) * x j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, hmul]
      ring
    have h0 := h fun j => (x j : ℂ)
    calc ∑' n, F n x = cexp (-(2 * π * I * ∑ j, ((a j : ℕ) : ℂ) / M * x j)) *
          theta_series_with_shift_gaussian_theta_transformations_3 M τ (fun j => (x j : ℂ)) (a, b) := by
            rw [theta_series_with_shift_gaussian_theta_transformations_3, ← tsum_mul_left]
            exact tsum_congr key
      _ = 0 := by rw [h0, mul_zero]
  let μ : Measure (Fin g → ℝ) := Measure.pi fun _ => volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hint : ∀ n, Integrable (F n) μ := by
    intro n
    refine Integrable.of_bound ?_ ‖coef n‖ (Filter.Eventually.of_forall fun x => (h_norm_eq_coef_norm n x).le)
    exact (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have summable_norm : Summable fun n => ∫ x, ‖F n x‖ ∂μ := by
    simp_rw [h_norm_eq_coef_norm, integral_const, smul_eq_mul]
    exact hsum.mul_left _
  have complex_sign_to_zmod2 : ∀ n, ∫ x, F n x ∂μ = coef n * ∏ j, if n j = 0 then (1 : ℂ) else 0 := by
    intro n
    simp only [F, μ]
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (f := fun j (t : ℝ) => cexp (2 * π * I * n j * t))]
    simp_rw [orthogonality_of_exponentials]
  have h_sum_bound_11 : ∑' n, ∫ x, F n x ∂μ = coef 0 := by
    rw [tsum_eq_single 0]
    · simp [complex_sign_to_zmod2]
    · intro n hn
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
      rw [complex_sign_to_zmod2, Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hj), mul_zero]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∫ x, ∑' n, F n x ∂μ = 0 := by
    simp_rw [hF, integral_zero]
  rw [← integral_tsum_of_summable_integral_norm hint summable_norm, h_sum_bound_11] at house_zero_eq_zero_house_function_and_theta_polynomials
  exact Complex.exp_ne_zero _ house_zero_eq_zero_house_function_and_theta_polynomials

end bounded_height_framework.gaussian_theta_transformations

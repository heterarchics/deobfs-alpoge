import Proofs.smooth_cutoff_function_2

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.approximation_norm_bounds

open bounded_height_framework.main_multivariable_approximation bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.weighted_integral_bounds

variable {n : ℕ}

theorem quadratic_form_le_card_norm_sq (y : complex_vector_main_multivariable_approximation n) : squared_norm_sum_main_multivariable_approximation y ≤ n * ‖y‖ ^ 2 := by
  unfold squared_norm_sum_main_multivariable_approximation
  calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : Fin n, ‖y‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) 2
    _ = n * ‖y‖ ^ 2 := by simp

theorem finrank_of : Module.finrank ℝ (complex_vector_main_multivariable_approximation n) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

theorem power_sqrt_decomposition {t : ℝ} (ht : 0 ≤ t) : t ^ ((n : ℝ) + 1 / 2) = t ^ n * Real.sqrt t := by
  rcases ht.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (by positivity), Real.sqrt_zero, mul_zero]
  · rw [Real.rpow_add h, Real.rpow_natCast, Real.sqrt_eq_rpow]

theorem approximation_with_norm_bound_approximation_norm_bounds (hH : cauchy_integral_torus) (hn : 0 < n) {R l : ℝ} (hR : 1 < R) (hl : 0 ≤ l) {v : complex_vector_main_multivariable_approximation n → ℝ}
    (fatou_component : ContinuousAt v 0) {g : complex_vector_main_multivariable_approximation n → ℂ} (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0) {M : ENNReal}
    (hM : M ≠ ⊤)
    (hex : ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ h : complex_vector_main_multivariable_approximation n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      top_val (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * squared_norm_sum_main_multivariable_approximation y + ((n : ℝ) + 1 / 2) * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2)) ≤ M) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ h : complex_vector_main_multivariable_approximation n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧
      top_val (ball 0 R) (fun y => ‖g y - h y‖ ^ 2)
        (fun y => v y - l / 4 * squared_norm_sum_main_multivariable_approximation y + ((n : ℝ) + 1 / 2) * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2)) ≤ M ∧
      ‖g 0‖ ≤ 2 * ‖h 0‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set a := g 0
  set δ := ‖a‖ / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨ρ₁, h_psi_prop_4, h_extra_31⟩ := Metric.continuousAt_iff.1 hg (δ / 2) (by positivity)
  obtain ⟨ρ₂, rho_two_exists, h_scaled_variance⟩ := Metric.continuousAt_iff.1 fatou_component 1 one_pos
  set V := volume.real (ball (0 : complex_vector_main_multivariable_approximation n) 1)
  have hV : 0 < V := by
    simp only [V, Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set T := M.toReal
  set k : ℝ := (n : ℝ) + 1 / 2
  set Q := 2 * Real.exp (v 0 + 1) * ((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1) * (T + 1)
  have hQ : 0 < Q := by positivity
  set ε := min (min 1 (min ρ₁ ρ₂)) (δ ^ 2 * V / (2 * Q))
  have hε0 : 0 < ε := by positivity
  have epsilon_minus_one_mem : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have epsilon_le_rho : ε ≤ ρ₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h_eps_le_rho : ε ≤ ρ₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have eps_times_one_minus_eps_zero : ε ≤ δ ^ 2 * V / (2 * Q) := min_le_right _ _
  obtain ⟨h, hh, top_val_eq⟩ := hex ε ⟨hε0, epsilon_minus_one_mem⟩
  refine ⟨ε, ⟨hε0, epsilon_minus_one_mem⟩, h, hh, top_val_eq, ?_⟩
  set w : complex_vector_main_multivariable_approximation n → ℝ := fun y => v y - l / 4 * squared_norm_sum_main_multivariable_approximation y + k * Real.log (squared_norm_sum_main_multivariable_approximation y + ε ^ 2)
  set B := Real.exp (v 0 + 1) * (((n : ℝ) + 1) * ε ^ 2) ^ k
  have hB : 0 ≤ B := by positivity
  have existence_special_eigenvector : ∀ z ∈ ball (0 : complex_vector_main_multivariable_approximation n) ε, ENNReal.ofReal (‖h z - a‖ ^ 2) ≤
      ENNReal.ofReal (2 * B) * ENNReal.ofReal (‖g z - h z‖ ^ 2 * Real.exp (-w z)) +
        ENNReal.ofReal (δ ^ 2 / 2) := by
    intro z hz
    have hz' : ‖z‖ < ε := mem_ball_zero_iff.1 hz
    have h_cond : ‖g z - a‖ < δ / 2 := by
      have := h_extra_31 (show dist z 0 < ρ₁ by rw [dist_zero_right]; linarith)
      rwa [dist_eq_norm] at this
    have h_val_bound_7 : v z ≤ v 0 + 1 := by
      have := h_scaled_variance (show dist z 0 < ρ₂ by rw [dist_zero_right]; linarith)
      rw [Real.dist_eq] at this
      linarith [(abs_lt.1 this).2]
    have hN := cone_squared_norm_nonnegativity z
    have theta_nonvanishing : squared_norm_sum_main_multivariable_approximation z + ε ^ 2 ≤ ((n : ℝ) + 1) * ε ^ 2 := by
      have h1 := quadratic_form_le_card_norm_sq z
      have h2 : ‖z‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz'.le 2
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]
    have hpos : 0 < squared_norm_sum_main_multivariable_approximation z + ε ^ 2 := by positivity
    have e_x_times_x_minus_one : Real.exp (w z) ≤ B := by
      have : Real.exp (w z) = Real.exp (v z) * Real.exp (-(l / 4 * squared_norm_sum_main_multivariable_approximation z)) * (squared_norm_sum_main_multivariable_approximation z + ε ^ 2) ^ k := by
        simp only [w]
        rw [Real.rpow_def_of_pos hpos, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [this]
      have h1 : Real.exp (-(l / 4 * squared_norm_sum_main_multivariable_approximation z)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h2 : (squared_norm_sum_main_multivariable_approximation z + ε ^ 2) ^ k ≤ (((n : ℝ) + 1) * ε ^ 2) ^ k :=
        Real.rpow_le_rpow hpos.le theta_nonvanishing (by positivity)
      calc Real.exp (v z) * Real.exp (-(l / 4 * squared_norm_sum_main_multivariable_approximation z)) * (squared_norm_sum_main_multivariable_approximation z + ε ^ 2) ^ k
          ≤ Real.exp (v 0 + 1) * 1 * (((n : ℝ) + 1) * ε ^ 2) ^ k := by
            gcongr
      _ = B := by ring
    have hsq : ‖h z - a‖ ^ 2 ≤ 2 * ‖g z - h z‖ ^ 2 + 2 * ‖g z - a‖ ^ 2 := by
      have : ‖h z - a‖ ≤ ‖g z - h z‖ + ‖g z - a‖ := by
        calc ‖h z - a‖ = ‖(g z - a) - (g z - h z)‖ := by congr 1; ring
          _ ≤ ‖g z - a‖ + ‖g z - h z‖ := norm_sub_le _ _
          _ = ‖g z - h z‖ + ‖g z - a‖ := add_comm _ _
      calc ‖h z - a‖ ^ 2 ≤ (‖g z - h z‖ + ‖g z - a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ ≤ 2 * ‖g z - h z‖ ^ 2 + 2 * ‖g z - a‖ ^ 2 := by nlinarith [sq_nonneg (‖g z - h z‖ - ‖g z - a‖)]
    have hgh : ‖g z - h z‖ ^ 2 ≤ B * (‖g z - h z‖ ^ 2 * Real.exp (-w z)) := by
      have e : ‖g z - h z‖ ^ 2 = Real.exp (w z) * (‖g z - h z‖ ^ 2 * Real.exp (-w z)) := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [e]
      refine mul_le_mul_of_nonneg_right e_x_times_x_minus_one (by positivity) |>.trans (le_of_eq ?_)
      rw [← e]
    have hfin : ‖h z - a‖ ^ 2 ≤ 2 * B * (‖g z - h z‖ ^ 2 * Real.exp (-w z)) + δ ^ 2 / 2 := by
      nlinarith [norm_nonneg (g z - a)]
    calc ENNReal.ofReal (‖h z - a‖ ^ 2) ≤ ENNReal.ofReal (2 * B * (‖g z - h z‖ ^ 2 * Real.exp (-w z)) + δ ^ 2 / 2) :=
          ENNReal.ofReal_le_ofReal hfin
      _ ≤ ENNReal.ofReal (2 * B * (‖g z - h z‖ ^ 2 * Real.exp (-w z))) + ENNReal.ofReal (δ ^ 2 / 2) :=
          ENNReal.ofReal_add_le
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]
  have alg_hom_result := ((hH n (ball 0 R) isOpen_ball).1 (fun z => h z - a) (hh.sub_const a)).2 0 ε hε0
    (ball_subset_ball (by linarith))
  have hint : ∫⁻ z in ball (0 : complex_vector_main_multivariable_approximation n) ε, ENNReal.ofReal (‖h z - a‖ ^ 2) ≤
      ENNReal.ofReal (2 * B) * M + ENNReal.ofReal (δ ^ 2 / 2) * volume (ball (0 : complex_vector_main_multivariable_approximation n) ε) := by
    calc ∫⁻ z in ball (0 : complex_vector_main_multivariable_approximation n) ε, ENNReal.ofReal (‖h z - a‖ ^ 2)
        ≤ ∫⁻ z in ball (0 : complex_vector_main_multivariable_approximation n) ε, (ENNReal.ofReal (2 * B) *
            ENNReal.ofReal (‖g z - h z‖ ^ 2 * Real.exp (-w z)) + ENNReal.ofReal (δ ^ 2 / 2)) :=
          setLIntegral_mono' measurableSet_ball existence_special_eigenvector
      _ = ENNReal.ofReal (2 * B) * (∫⁻ z in ball (0 : complex_vector_main_multivariable_approximation n) ε,
            ENNReal.ofReal (‖g z - h z‖ ^ 2 * Real.exp (-w z))) +
            ENNReal.ofReal (δ ^ 2 / 2) * volume (ball (0 : complex_vector_main_multivariable_approximation n) ε) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ ≤ ENNReal.ofReal (2 * B) * M + ENNReal.ofReal (δ ^ 2 / 2) * volume (ball (0 : complex_vector_main_multivariable_approximation n) ε) := by
          gcongr
          exact (lintegral_mono_set (ball_subset_ball (by linarith))).trans top_val_eq
  have h_ball_volume : volume (ball (0 : complex_vector_main_multivariable_approximation n) ε) = ENNReal.ofReal (ε ^ (2 * n) * V) := by
    rw [Measure.addHaar_ball _ _ hε0.le, finrank_of, ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [V, Measure.real]
    rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hM' : M = ENNReal.ofReal T := (ENNReal.ofReal_toReal hM).symm
  have h_trans_bound := alg_hom_result.trans hint
  rw [h_ball_volume, hM', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h_trans_bound
  have b_witness : B = Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * (ε ^ (2 * n) * ε) := by
    simp only [B]
    rw [power_sqrt_decomposition (by positivity), mul_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq hε0.le, ← pow_mul]
    ring
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have h_house_sum_bound : 0 < ε ^ (2 * n) * V := by positivity
  have v_le_bound_expr : 2 * B * T ≤ δ ^ 2 / 2 * (ε ^ (2 * n) * V) := by
    rw [b_witness]
    have h_eps_bound_2 : ε * (2 * Q) ≤ δ ^ 2 * V := by
      rw [le_div_iff₀ (by positivity)] at eps_times_one_minus_eps_zero
      linarith
    have : 2 * (Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * ε) * T ≤ δ ^ 2 / 2 * V := by
      have analytic_approx : T ≤ T + 1 := by linarith
      have hP : 0 ≤ Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * ε := by positivity
      calc 2 * (Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * ε) * T
          ≤ 2 * (Real.exp (v 0 + 1) * (((n : ℝ) + 1) ^ n * Real.sqrt ((n : ℝ) + 1)) * ε) * (T + 1) := by gcongr
        _ = ε * (2 * Q) / 2 := by simp only [Q]; ring
        _ ≤ δ ^ 2 * V / 2 := by linarith
        _ = δ ^ 2 / 2 * V := by ring
    have hε2 : 0 ≤ ε ^ (2 * n) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hε2]
  have h_alg_indep_apply : ‖h 0 - a‖ ^ 2 ≤ δ ^ 2 := by
    have h1 : ‖h 0 - a‖ ^ 2 * (ε ^ (2 * n) * V) ≤ δ ^ 2 * (ε ^ (2 * n) * V) := by nlinarith
    exact le_of_mul_le_mul_right h1 h_house_sum_bound
  have norm_close : ‖h 0 - a‖ ≤ δ := by
    nlinarith [norm_nonneg (h 0 - a)]
  have : ‖a‖ ≤ ‖h 0‖ + ‖h 0 - a‖ := by
    calc ‖a‖ = ‖h 0 - (h 0 - a)‖ := by congr 1; ring
      _ ≤ ‖h 0‖ + ‖h 0 - a‖ := norm_sub_le _ _
  simp only [δ] at norm_close
  linarith

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.approximation_norm_bounds

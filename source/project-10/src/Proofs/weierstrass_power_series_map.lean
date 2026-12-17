module
public import Proofs.formal_group_weierstrass

public section

namespace valuation_height_bounds_4

open PowerSeries

section Map

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

private lemma constant_coeff_map_commutes_valuation_height_bounds_5 (φ : A⟦X⟧) :
    constantCoeff (map f φ) = f (constantCoeff φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma derivative_map_commutes (φ : A⟦X⟧) :
    derivative (map f φ) = map f (derivative φ) := by
  ext n
  simp [coeff_derivative, coeff_map]

private lemma formal_group_map_ring_hom (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧}
    (h : formal_group_curve_eq W P) : formal_group_curve_eq (W.map f) (map f P.1, map f P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [constant_coeff_map_commutes_valuation_height_bounds_5, h1], by simp [constant_coeff_map_commutes_valuation_height_bounds_5, h2], ?_⟩
  have := congrArg (map f) h3
  simpa [map_C] using this

private lemma weierstrass_polynomial_map_commutes (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) :
    map f (formal_group_derivative_factor W P) = formal_group_derivative_factor (W.map f) (map f P.1, map f P.2) := by
  have h2 : map f (2 : A⟦X⟧) = 2 := map_ofNat _ 2
  have h3 : map f (3 : A⟦X⟧) = 3 := map_ofNat _ 3
  simp [formal_group_derivative_factor, map_C, h2, h3]

private lemma weierstrass_divisibility_preserved_under_map (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧}
    (h : formal_group_derivative_condition W P φ) : formal_group_derivative_condition (W.map f) (map f P.1, map f P.2) (map f φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [constant_coeff_map_commutes_valuation_height_bounds_5, h1, map_zero], ?_⟩
  have := congrArg (map f) h2
  rw [map_mul, ← derivative_map_commutes, ← derivative_map_commutes, weierstrass_polynomial_map_commutes] at this
  exact this

end Map

private lemma map_int_to_rat_to_complex_eq_int_to_complex (ψ : ℤ⟦X⟧) :
    map (Rat.castHom ℂ) (map (Int.castRingHom ℚ) ψ) = map (Int.castRingHom ℂ) ψ := by
  ext n
  simp [coeff_map]

private lemma coeff_div_n_bounded_by_n {a : ℕ → ℤ} (ha : divisor_bound_coefficients a) (n : ℕ) :
    ‖(a n : ℂ) / n‖ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn']
  have hcard : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have half_pow_sq : √(n : ℝ) ≤ n := (Real.sqrt_le_left hn'.le).2 (by nlinarith)
  calc ‖(a n : ℂ)‖ = |(a n : ℝ)| := Complex.norm_intCast (a n)
    _ ≤ n.divisors.card * √(n : ℝ) := ha n
    _ ≤ n * n := mul_le_mul hcard half_pow_sq (Real.sqrt_nonneg _) hn'.le

private lemma has_sum_near_zero {a : ℕ → ℤ} (ha : divisor_bound_coefficients a) :
    ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) (formal_l_series a q) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  have hq' : ‖(‖q‖ : ℝ)‖ < 1 := by simpa using hq
  have hs : Summable (fun n : ℕ ↦ (a n : ℂ) / n * q ^ n) :=
    Summable.of_norm_bounded (g := fun n : ℕ ↦ (n : ℝ) ^ 1 * ‖q‖ ^ n)
      (summable_pow_mul_geometric_of_norm_lt_one 1 hq') fun n ↦ by
        rw [norm_mul, norm_pow, pow_one]
        exact mul_le_mul_of_nonneg_right (coeff_div_n_bounded_by_n ha n) (by positivity)
  have hc : (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) = fun n ↦ (a n : ℂ) / n * q ^ n := by
    ext n
    simp [coeff_map]
  rw [hc, formal_l_series]
  exact hs.hasSum

theorem main_result_58 : main_theorem_implication_chain_valuation_height_bounds_5_5 := by
  intro h_intro_var_18 delta_mul_integral h_analyticity_lattice hs_component h_intro_var_4 homog_poly_span_dim W L a h_a_2 hL ha
  have phi_bound : constantCoeff (PowerSeries.mk fun n ↦ (a n : ℚ) / n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  obtain ⟨P, hP, log_norm_bound⟩ := h_intro_var_18 W _ phi_bound (delta_mul_integral W a ha)
  have hPc := formal_group_map_ring_hom (Int.castRingHom ℂ) W hP
  have weierstrass_preserved := weierstrass_divisibility_preserved_under_map (Rat.castHom ℂ) _ log_norm_bound
  rw [WeierstrassCurve.map_map, map_int_to_rat_to_complex_eq_int_to_complex, map_int_to_rat_to_complex_eq_int_to_complex,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
      RingHom.ext_int _ _] at weierstrass_preserved
  obtain ⟨Q, hQ, log_p_le_bound, h_sum_ne_zero⟩ :=
    h_analyticity_lattice _ L hL _ (formal_l_series a) weierstrass_preserved.1 (has_sum_near_zero (homog_poly_span_dim W a ha))
  have distance_triangle_ineq := ((hs_component ℂ _).2 Q _ _ _ hQ hPc log_p_le_bound weierstrass_preserved)
  have h_q_plus_one_bound : Q.1 = map (Int.castRingHom ℂ) P.1 := by
    ext n
    exact ((distance_triangle_ineq (n + 1)).1.mpr fun _ _ ↦ rfl) n (Nat.lt_succ_self n)
  have hQ' : formal_group_curve_eq (W.map (Int.castRingHom ℂ)) (map (Int.castRingHom ℂ) P.1, Q.2) := by
    rw [← h_q_plus_one_bound]
    exact hQ
  have card_lower_bound_2 : Q.2 = map (Int.castRingHom ℂ) P.2 :=
    (h_intro_var_4 ℂ _ _ hPc.1).unique hQ' hPc
  refine ⟨fun n ↦ coeff n P.2, ?_⟩
  filter_upwards [h_sum_ne_zero] with q hq
  rw [card_lower_bound_2] at hq
  simpa [coeff_map] using hq

end valuation_height_bounds_4

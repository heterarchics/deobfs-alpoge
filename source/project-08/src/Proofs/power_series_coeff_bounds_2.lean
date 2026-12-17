module
public import Proofs.monjoe_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

private theorem derivative_commutes_with_map_valuation_height_bounds_5_2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (φ : R⟦X⟧) : map f (derivative φ) = derivative (map f φ) := by
  ext n
  simp [coeff_derivative]

private theorem commutes_with_map_valuation_height_bounds_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (φ : R⟦X⟧) : map f (monjoe_power_series_expression (j₀ : R) φ) = monjoe_power_series_expression (j₀ : S) (map f φ) := by
  simp only [monjoe_power_series_expression, map_sub, map_add, map_mul, map_pow, map_ofNat, map_X, map_intCast,
    derivative_commutes_with_map_valuation_height_bounds_5_2]

private theorem power_series_coefficient_identities (j₀ : ℤ) (p : ℕ → Polynomial ℚ)
    (hp : ∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      modular_equation_condition (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n))) :
    constantCoeff (PowerSeries.mk p) = 0 ∧ coeff 1 (PowerSeries.mk p) = Polynomial.X ∧
      monjoe_power_series_expression (j₀ : Polynomial ℚ) (PowerSeries.mk p) = 0 := by
  set ι := algebraMap (Polynomial ℚ) (RatFunc ℚ) with h_renamed
  have hι : Function.Injective ι := RatFunc.algebraMap_injective ℚ
  have main_conjunction_third_group_holds : (PowerSeries.mk fun n => Polynomial.aeval (RatFunc.X : RatFunc ℚ) (p n)) =
      map ι (PowerSeries.mk p) := by
    ext n
    rw [coeff_mk, coeff_map, coeff_mk, ← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
      Polynomial.aeval_X_left_apply]
  obtain ⟨h0, h1, h2⟩ := hp (RatFunc ℚ) RatFunc.X RatFunc.X_ne_zero
  rw [main_conjunction_third_group_holds] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · apply hι
    rw [map_zero, ← h0, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      coeff_map]
  · apply hι
    rw [← coeff_map, h1, RatFunc.algebraMap_X]
  · apply map_injective ι hι
    rw [commutes_with_map_valuation_height_bounds_5, map_zero, monjoe_power_series_expression, h2 _ _ rfl rfl, sub_self]

private theorem zero_formula (m : ℕ) :
    monjoe_coefficient_bound 0 (m + 2) =
      ((2 ^ 25 * 3 ^ 10 * ((m + 1) * (3 * m + 2) * (3 * m + 4)) : ℕ) : ℤ) := by
  simp only [monjoe_coefficient_bound]
  push_cast
  ring

private theorem x_1728_formula (m : ℕ) :
    monjoe_coefficient_bound 1728 (m + 2) =
      ((2 ^ 23 * 3 ^ 12 * ((m + 1) * (2 * m + 1) * (2 * m + 3)) : ℕ) : ℤ) := by
  simp only [monjoe_coefficient_bound, show ((1728 : ℤ) = 0) = False by norm_num, reduceIte]
  push_cast
  ring

private theorem divisibility_2pow5_3pow3_factorial (n : ℕ) (hn : 2 ≤ n) : 2 ^ 5 * 3 ^ 3 ∣ 6 * (3 * n + 1).factorial := by
  have h7 : (7 : ℕ).factorial ∣ (3 * n + 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have h_pow_bound_6 : 144 ∣ (7 : ℕ).factorial := by decide
  have : 6 * 144 ∣ 6 * (3 * n + 1).factorial := Nat.mul_dvd_mul_left 6 (h_pow_bound_6.trans h7)
  simpa using this

private theorem product_divides_factorial_cubed (n a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a ≤ 3 * n + 1) (hb' : b ≤ 3 * n + 1) (hc' : c ≤ 3 * n + 1) :
    a * b * c ∣ (6 * (3 * n + 1).factorial) ^ 3 := by
  have hF : (3 * n + 1).factorial ∣ 6 * (3 * n + 1).factorial := dvd_mul_left _ _
  rw [pow_three, ← mul_assoc]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul ((Nat.dvd_factorial ha ha').trans hF)
    ((Nat.dvd_factorial hb hb').trans hF)) ((Nat.dvd_factorial hc hc').trans hF)

private theorem j0_value_divides_factorial_power (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (N n : ℕ) (hN : 2 ≤ N)
    (h_n_inl : N ≤ n) : monjoe_coefficient_bound j₀ N ≠ 0 ∧
      monjoe_coefficient_bound j₀ N ∣ ((6 * (3 * n + 1).factorial : ℕ) : ℤ) ^ 8 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hb := divisibility_2pow5_3pow3_factorial n (by omega)
  have h5 : (2 ^ 5 * 3 ^ 3) ^ 5 ∣ (6 * (3 * n + 1).factorial) ^ 5 := pow_dvd_pow_of_dvd hb 5
  have hsplit : (6 * (3 * n + 1).factorial) ^ 8 =
      (6 * (3 * n + 1).factorial) ^ 5 * (6 * (3 * n + 1).factorial) ^ 3 := by ring
  rw [← Nat.cast_pow]
  rcases hj with rfl | rfl
  · rw [zero_formula]
    refine ⟨by positivity, Int.natCast_dvd_natCast.mpr ?_⟩
    rw [hsplit]
    refine Nat.mul_dvd_mul (Dvd.dvd.trans ?_ h5)
      (product_divides_factorial_cubed n _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact ⟨3 ^ 5, by norm_num⟩
  · rw [x_1728_formula]
    refine ⟨by positivity, Int.natCast_dvd_natCast.mpr ?_⟩
    rw [hsplit]
    refine Nat.mul_dvd_mul (Dvd.dvd.trans ?_ h5)
      (product_divides_factorial_cubed n _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact ⟨2 ^ 2 * 3 ^ 3, by norm_num⟩

private theorem factorial_lower_bounds (n : ℕ) (hn : 2 ≤ n) :
    30240 ≤ 6 * (3 * n + 1).factorial ∧ n + 2 ≤ 6 * (3 * n + 1).factorial := by
  have h7 : (7 : ℕ).factorial ≤ (3 * n + 1).factorial := Nat.factorial_le (by omega)
  have hs : 3 * n + 1 ≤ (3 * n + 1).factorial := Nat.self_le_factorial _
  have : (7 : ℕ).factorial = 5040 := by decide
  constructor <;> omega

private theorem coeff_divisibility_modular_form (hR : monjoe_coefficient_recurrence_valuation_height_bounds_5_3) (hW : height_condition_axioms) (hD : monjoe_height_bound_statement)
    (j₀ : ℤ) (φ : (Polynomial ℚ)⟦X⟧) (hj : j₀ = 0 ∨ j₀ = 1728) (h0 : constantCoeff φ = 0)
    (h1 : coeff 1 φ = Polynomial.X) (hE : monjoe_power_series_expression (j₀ : Polynomial ℚ) φ = 0) (n : ℕ)
    (hn : 2 ≤ n) : ∀ N, 2 ≤ N → N ≤ n →
      h_height_condition (6 * (3 * n + 1).factorial) (100 * ((N : ℤ) - 1) - 50) (coeff N φ) := by
  obtain ⟨h_param_bounds, term_jcebhb⟩ := factorial_lower_bounds n hn
  obtain ⟨hmono, -, -, -, -, -, hneg, -, log_height_division_bound, h_x_cubed_le, -, -⟩ :=
    hW (6 * (3 * n + 1).factorial) (by omega)
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN h_n_inl
  have hrec := hR (Polynomial ℚ) j₀ φ N hj hN h0
  rw [hE, map_zero, h1] at hrec
  have hB := hD (6 * (3 * n + 1).factorial) N j₀ φ hj hN h_param_bounds (by omega) h0 h1
    (fun k hk transition_bound => ih k transition_bound hk (by omega))
  have heq : Polynomial.C ((monjoe_coefficient_bound j₀ N : ℤ) : ℚ) * (Polynomial.X ^ 3 * coeff N φ) =
      -coeff (N + 1) (monjoe_power_series_expression (j₀ : Polynomial ℚ) (trunc N φ : (Polynomial ℚ)⟦X⟧)) := by
    rw [Polynomial.C_eq_intCast]
    linear_combination -hrec
  obtain ⟨l_pos, h_theta_4⟩ := j0_value_divides_factorial_power j₀ hj N n hN h_n_inl
  have reduce_polynomial_identity_to_S := log_height_division_bound _ 8 _ _ l_pos h_theta_4 (heq ▸ hneg _ _ hB)
  exact hmono _ _ _ (by push_cast; omega) (h_x_cubed_le _ _ reduce_polynomial_identity_to_S)

theorem monjoe_pipeline_holds : monjoe_pipeline := by
  intro hR hW hD j₀ p hj _ hp n
  obtain ⟨h0, h1, hE⟩ := power_series_coefficient_identities j₀ p hp
  have h_coeff_vanishes_3 : 2 ≤ 6 * (3 * n + 1).factorial := by
    have := Nat.factorial_pos (3 * n + 1)
    omega
  obtain ⟨-, house_zero_eq_zero_house_function_and_theta_polynomials, hX, -, -, -, -, -, -, -, -, hfin⟩ := hW _ h_coeff_vanishes_3
  have house_pow_le_pow_house : ∀ a b : ℕ, a ≤ b →
      (6 * (3 * n + 1).factorial) ^ a ≤ (6 * (3 * n + 1).factorial) ^ b :=
    fun a b hab => Nat.pow_le_pow_right (by omega) hab
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
  · have hp0 : p 0 = 0 := by simpa using h0
    obtain ⟨Q, hQ, hQb⟩ := hfin 0 (100 * 0) (p 0) (by rw [hp0]; exact house_zero_eq_zero_house_function_and_theta_polynomials 0) (by omega)
    exact ⟨Q, hQ, fun i => (hQb i).trans (house_pow_le_pow_house _ _ (by omega))⟩
  · have hp1 : p 1 = Polynomial.X := by simpa using h1
    obtain ⟨Q, hQ, hQb⟩ := hfin 0 (100 * 1) (p 1) (by rw [hp1]; exact hX) (by omega)
    exact ⟨Q, hQ, fun i => (hQb i).trans (house_pow_le_pow_house _ _ (by omega))⟩
  · have h_pos_zero_two := coeff_divisibility_modular_form hR hW hD j₀ (PowerSeries.mk p) hj h0 h1 hE n hn n hn le_rfl
    rw [coeff_mk] at h_pos_zero_two
    have tag_bound : h_height_condition (6 * (3 * n + 1).factorial) ((100 * n - 150 : ℕ) : ℤ) (p n) := by
      convert h_pos_zero_two using 2
      push_cast [Nat.cast_sub (by omega : 150 ≤ 100 * n)]
      ring
    obtain ⟨Q, hQ, hQb⟩ := hfin (100 * n - 150) (100 * n) (p n) tag_bound (by omega)
    exact ⟨Q, hQ, fun i => (hQb i).trans (house_pow_le_pow_house _ _ (by omega))⟩

end valuation_height_bounds_4

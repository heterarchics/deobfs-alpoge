module
public import Proofs.height_discriminant_bounds_3

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

private lemma not_p_div_factorial_smul_Q {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0)
    (hR : no_high_power_divisibility A B) (complexification_tensor_lift : factorial_smoothing_not_bad) (hL2 : twelve_smoothing_not_bad) {p : ℕ}
    (hp : p ∈ small_large_primes_of_discriminant A B) (Q : elliptic_curve_points_type A B) :
    ¬ bad_reduction_at_p p ((58).factorial • Q) := by
  simp only [small_large_primes_of_discriminant, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hpd, -⟩, h5, hn⟩ := hp
  have h_dvd_discr : (p : ℤ) ∣ elliptic_curve_discriminant A B := Int.natCast_dvd.mpr hpd
  by_cases hA : (p : ℤ) ∣ A
  · obtain ⟨m, hm⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    rw [hm, mul_smul]
    exact hL2 A B hD p hpp h5 h_dvd_discr hA (hR p hpp) (m • Q)
  · obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial
      (show padicValInt p (elliptic_curve_discriminant A B) + 2 ≤ 58 by omega)
    rw [hm, mul_smul]
    exact complexification_tensor_lift A B hD p hpp h5 h_dvd_discr hA (m • Q)

private lemma not_p_div_pow2_factorial_smul_P {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0)
    (hR : no_high_power_divisibility A B) (complexification_tensor_lift : factorial_smoothing_not_bad) (hL2 : twelve_smoothing_not_bad) {p : ℕ}
    (hp : p ∈ small_large_primes_of_discriminant A B) (P : elliptic_curve_points_type A B) (c i : ℕ) :
    ¬ bad_reduction_at_p p ((2 ^ i) • ((c * (58).factorial) • P)) := by
  have h : (2 ^ i) • ((c * (58).factorial) • P) = (58).factorial • ((2 ^ i * c) • P) := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    ring
  rw [h]
  exact not_p_div_factorial_smul_Q hD hR complexification_tensor_lift hL2 hp _

private lemma smul_ne_zero_of_not_fin_add_order {A B : ℤ} {P : elliptic_curve_points_type A B}
    (hP : ¬ IsOfFinAddOrder P) {c : ℕ} (hc : 0 < c) : c • P ≠ 0 := fun h ↦
  hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c, hc, h⟩)

private lemma injective_smul_xRep {A B : ℤ} {P : elliptic_curve_points_type A B} (hP : ¬ IsOfFinAddOrder P)
    {ι : Type} (c : ι → ℕ) (hc : ∀ b, 0 < c b) (hinj : Function.Injective c) :
    Function.Injective fun b ↦ (c b • P).xRep := by
  intro b b' h
  have h' : (c b • P).xRep = (c b' • P).xRep := h
  rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep h' with h'' | h''
  · exact hinj (injective_nsmul_iff_not_isOfFinAddOrder.mpr hP h'')
  · exfalso
    have hb := hc b
    refine hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨c b + c b', by omega, ?_⟩)
    rw [add_nsmul, h'', neg_add_cancel]

private lemma exp_growth_dominates_linear (C : ℝ) (N : ℕ) (hN : 41 + 160 * |C| ≤ (N : ℝ)) :
    1 ≤ (4 : ℝ) ^ N * ((4 : ℝ) ^ N - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (N + 1) * ((N + 1 : ℕ) : ℝ)) := by
  have hc : 0 ≤ |C| := abs_nonneg C
  have house_pow_le_pow_house : N * (N + 1) ≤ 4 ^ N := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h4 : (4 : ℕ) ^ N = 2 ^ N * 2 ^ N := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    exact Nat.mul_le_mul h1.le h1
  have hn : (N : ℝ) * (N + 1) ≤ (4 : ℝ) ^ N := by exact_mod_cast house_pow_le_pow_house
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hA : 40 + 160 * |C| * (N + 1) ≤ (4 : ℝ) ^ N - 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0 : ℝ) ≤ N + 1)]
  have hB : (1 : ℝ) ≤ 4 ^ N := one_le_pow₀ (by norm_num)
  have H_product_rule := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 4 ^ N)
  push_cast
  rw [pow_succ]
  nlinarith

private lemma specific_n_bound :
    41 + 160 * |((derived_exponent : ℕ) : ℝ)| ≤ ((main_exponent : ℕ) : ℝ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  simp only [main_exponent, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, le_refl]

private lemma cauchy_schwarz_weighted_bound {a s k S r h complex_valued_function log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
    (h_ker_finrank_eq : 0 ≤ k * r) (left_kernel_of_one_minus_eps : 0 ≤ J) (generic_point_eq : 1 ≤ a / 20 - |complex_valued_function| * (k * r))
    (j_squared_eq_neg_one : 2 * (a * |log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds|) ≤ J) (as_bound : a * s ≤ (k - 1) * (S * h) + complex_valued_function * k * r * J)
    (top_val_eq : J / 20 - log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds ≤ s) : 1 / (2 * ((k - 1) * S)) * J ≤ h := by
  have h1 : a * (J / 20 - log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds) ≤ a * s := mul_le_mul_of_nonneg_left top_val_eq ha
  have h2 : complex_valued_function * (k * r) * J ≤ |complex_valued_function| * (k * r) * J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self complex_valued_function) h_ker_finrank_eq) left_kernel_of_one_minus_eps
  have h3 : J ≤ (a / 20 - |complex_valued_function| * (k * r)) * J := le_mul_of_one_le_left left_kernel_of_one_minus_eps generic_point_eq
  have h4 : a * log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds ≤ a * |log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds| := mul_le_mul_of_nonneg_left (le_abs_self log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds) ha
  have h5 : J ≤ 2 * ((k - 1) * S * h) := by nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

private lemma sqrt_coeff_positive (m : ℕ) : 0 < ((4 : ℝ) ^ (m + 1) - 1) *
    (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ) := by
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  refine mul_pos (by linarith) (Nat.cast_pos.mpr (Finset.sum_pos (fun i _ ↦ by positivity) ?_))
  exact Finset.nonempty_range_iff.mpr (by positivity)

private lemma height_lower_bound_for_point (K m : ℕ) (hQ : height_quadratic_homogeneity)
    (hF : prime_sum_height_inequality derived_exponent) (complexification_tensor_lift : factorial_smoothing_not_bad) (hL2 : twelve_smoothing_not_bad)
    (hS : discriminant_log_lower_bound (linear_in_K K))
    (hm : 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |((derived_exponent : ℕ) : ℝ)| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)))
    {A B : ℤ} (hD : elliptic_curve_discriminant A B ≠ 0) (hR : no_high_power_divisibility A B)
    (j_squared_eq_neg_one : 2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((linear_in_K K : ℕ) : ℝ)|) ≤
      log_height_bound_valuation_height_bounds_5_3 A B)
    (P : elliptic_curve_points_type A B) (hP : ¬ IsOfFinAddOrder P) :
    1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) *
      (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ))) *
        log_height_bound_valuation_height_bounds_5_3 A B ≤ canonical_height_valuation_height_bounds_5_3 P := by
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * Nat.factorial 58
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have c_injective : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * Nat.factorial 58 = ((e b' : ℕ) + 1) * Nat.factorial 58 := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with h_s_def_3
  have hcard : Fintype.card (Fin (m + 1) → Fin 4) = 4 ^ (m + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have hw : ∑ b, c b ^ 2 =
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 := by
    rw [← hcard]
    exact (Equiv.sum_comp e (fun i ↦ (((i : ℕ) + 1) * Nat.factorial 58) ^ 2)).trans
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((i + 1) * Nat.factorial 58) ^ 2) _)
  have w_omega_bound : S = (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * Nat.factorial 58) ^ 2 : ℕ))
      : ℝ) := by
    rw [h_s_def_3, ← hw, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ ↦ (Nat.cast_pow _ _).symm
  rw [← w_omega_bound]
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := by
    rw [w_omega_bound]
    exact sqrt_coeff_positive m
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 with ha_def
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have hT : ∀ p ∈ small_large_primes_of_discriminant A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ elliptic_curve_discriminant A B ∧
      ∀ b (i : ℕ), ¬ bad_reduction_at_p p ((2 ^ i) • (c b • P)) := by
    intro p hp
    have hp' := hp
    simp only [small_large_primes_of_discriminant, Finset.mem_filter, Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ not_p_div_pow2_factorial_smul_P hD hR complexification_tensor_lift hL2 hp P _ i⟩
  have as_bound := hF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ smul_ne_zero_of_not_fin_add_order hP (hcpos b))
    (injective_smul_xRep hP c hcpos c_injective) (small_large_primes_of_discriminant A B) hT
  have hsum : ∑ b, canonical_height_valuation_height_bounds_5_3 (c b • P) = S * canonical_height_valuation_height_bounds_5_3 P := by
    rw [h_s_def_3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at as_bound
  have left_kernel_of_one_minus_eps : 0 ≤ log_height_bound_valuation_height_bounds_5_3 A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact cauchy_schwarz_weighted_bound ha hK (by positivity) left_kernel_of_one_minus_eps hm j_squared_eq_neg_one as_bound (hS A B hD hR)

private lemma height_bound_nat_specialization (K m S a : ℕ) (hQ : height_quadratic_homogeneity)
    (hF : prime_sum_height_inequality derived_exponent) (complexification_tensor_lift : factorial_smoothing_not_bad) (hL2 : twelve_smoothing_not_bad)
    (hS : discriminant_log_lower_bound (linear_in_K K))
    (hm : 41 + 160 * |((derived_exponent : ℕ) : ℝ)| ≤ (m : ℝ))
    (w_omega_bound : S = ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2)
    (ha : a = 4 ^ m * (4 ^ m - 1) / 2) :
    non_finite_order_height_lower_bound (1 / ((2 * (4 ^ (m + 1) - 1) * S : ℕ) : ℝ))
      ((2 * a * linear_in_K K : ℕ) : ℝ) := by
  subst w_omega_bound ha
  have h1 : 1 ≤ 4 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h_coeff_eq_11 : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have hden : ((2 * (4 ^ (m + 1) - 1) *
      ∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ) : ℝ) =
      2 * (((4 : ℝ) ^ (m + 1) - 1) *
        (((∑ i ∈ Finset.range (4 ^ (m + 1)), ((i + 1) * (58).factorial) ^ 2 : ℕ)) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1]
    push_cast
    ring
  have h_lift_preserves_pair : ((4 ^ m * (4 ^ m - 1) / 2 : ℕ) : ℝ) = (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self _).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub h_coeff_eq_11]
    push_cast
    ring
  have hsize : ((2 * (4 ^ m * (4 ^ m - 1) / 2) * linear_in_K K : ℕ) : ℝ) =
      2 * ((4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 * |((linear_in_K K : ℕ) : ℝ)|) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_mul, h_lift_preserves_pair]
    push_cast
    ring
  refine ⟨?_, fun A B hD hR j_squared_eq_neg_one P hP ↦ ?_⟩
  · rw [hden]
    exact one_div_pos.mpr (by linarith [sqrt_coeff_positive m])
  · rw [hsize] at j_squared_eq_neg_one
    rw [hden]
    exact height_lower_bound_for_point K m hQ hF complexification_tensor_lift hL2 hS (exp_growth_dominates_linear _ _ hm) hD hR j_squared_eq_neg_one P hP

theorem non_torsion_height_lower_bound : non_torsion_height_bound_from_K := by
  intro K hQ hF complexification_tensor_lift hL2 hS
  exact height_bound_nat_specialization K main_exponent ((fun _ : ℕ ↦ sum_of_squares_bound_valuation_height_bounds_5) K)
    ((fun _ : ℕ ↦ euler_phi_value) K) hQ hF complexification_tensor_lift hL2 hS specific_n_bound rfl rfl

end valuation_height_bounds_4

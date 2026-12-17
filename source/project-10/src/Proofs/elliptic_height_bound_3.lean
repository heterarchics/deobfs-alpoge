module
public import Proofs.elliptic_curve_height_2

public section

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

private lemma exists_m_dominating_constant (C : ℝ) :
    ∃ m : ℕ, 1 ≤ (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2 / 20 -
      |C| * ((4 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) := by
  set N : ℕ := ⌈41 + 160 * |C|⌉₊
  refine ⟨N, ?_⟩
  have hN : 41 + 160 * |C| ≤ (N : ℝ) := Nat.le_ceil _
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

private lemma height_lower_bound_from_inequalities {a s k S r h complex_valued_function log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds J : ℝ} (ha : 0 ≤ a) (hK : 0 < (k - 1) * S)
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

theorem main_result_bundle : auxiliary_conclusions_bundle := by
  intro hQ hF _ complexification_tensor_lift hL2 hS
  obtain ⟨complex_valued_function, hCF⟩ := hF
  obtain ⟨log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds, hCS⟩ := hS
  obtain ⟨m, hm⟩ := exists_m_dominating_constant complex_valued_function
  set e := Fintype.equivFin (Fin (m + 1) → Fin 4)
  set c : (Fin (m + 1) → Fin 4) → ℕ := fun b ↦ ((e b : ℕ) + 1) * (58).factorial
  have hcpos : ∀ b, 0 < c b := fun b ↦ Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  have c_injective : Function.Injective c := by
    intro b b' h
    have h' : ((e b : ℕ) + 1) * (58).factorial = ((e b' : ℕ) + 1) * (58).factorial := h
    have h'' := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h'
    exact e.injective (Fin.ext (by omega))
  set S : ℝ := ∑ b, ((c b : ℕ) : ℝ) ^ 2 with h_s_def_3
  have h_u_pos : 0 < S := Finset.sum_pos (fun b _ ↦ by have := hcpos b; positivity)
    Finset.univ_nonempty
  have hk : (4 : ℝ) ≤ 4 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  have hK : 0 < ((4 : ℝ) ^ (m + 1) - 1) * S := mul_pos (by linarith) h_u_pos
  set a : ℝ := (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) / 2
  have ha : 0 ≤ a := by
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  refine ⟨1 / (2 * (((4 : ℝ) ^ (m + 1) - 1) * S)), 2 * (a * |log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds|), by positivity, ?_⟩
  intro A B hD hR j_squared_eq_neg_one P hP
  have hT : ∀ p ∈ small_large_primes_of_discriminant A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ elliptic_curve_discriminant A B ∧
      ∀ b (i : ℕ), ¬ bad_reduction_at_p p ((2 ^ i) • (c b • P)) := fun p hp ↦ by
    have hp' := Finset.mem_filter.mp hp
    rw [Nat.mem_primeFactors] at hp'
    exact ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1,
      fun b i ↦ not_p_div_pow2_factorial_smul_P hD hR complexification_tensor_lift hL2 hp P _ i⟩
  have as_bound := hCF A B hD (m + 1) (by omega) (fun b ↦ c b • P)
    (fun b ↦ smul_ne_zero_of_not_fin_add_order hP (hcpos b))
    (injective_smul_xRep hP c hcpos c_injective) (small_large_primes_of_discriminant A B) hT
  have hsum : ∑ b, canonical_height_valuation_height_bounds_5_3 (c b • P) = S * canonical_height_valuation_height_bounds_5_3 P := by
    rw [h_s_def_3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← natCast_zsmul, hQ A B hD, Int.cast_natCast]
  rw [hsum, Nat.add_sub_cancel] at as_bound
  have left_kernel_of_one_minus_eps : 0 ≤ log_height_bound_valuation_height_bounds_5_3 A B :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  exact height_lower_bound_from_inequalities ha hK (by positivity) left_kernel_of_one_minus_eps hm j_squared_eq_neg_one as_bound (hCS A B hD hR)

end valuation_height_bounds_4

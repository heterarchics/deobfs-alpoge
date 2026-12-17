import Proofs.schneider_transcendence_height
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section

open Height Polynomial Filter Asymptotics

namespace bounded_height_framework_2.schneider_transcendence_height.height_bound_rational_poly

theorem integer_sequence_from_rational_poly (p : Polynomial ℚ) :
    ∃ (P : ℕ → ℤ) (c : ℤ), c ≠ 0 ∧ ∀ n : ℕ, (P n : ℚ) = c * p.eval (n : ℚ) := by
  obtain ⟨c, hc, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨fun n => (IsLocalization.integerNormalization (nonZeroDivisors ℤ) p).eval (n : ℤ), c,
    nonZeroDivisors.ne_zero hc, fun n => ?_⟩
  have := congrArg (Polynomial.eval ((n : ℤ) : ℚ)) hP
  simpa [zsmul_eq_mul] using this

theorem coprime_integer_sequences_with_common_divisor (f g : Polynomial ℚ) (hfg : IsCoprime f g) :
    ∃ (a b : ℕ → ℤ) (B R : ℤ), B ≠ 0 ∧ R ≠ 0 ∧ ∀ n : ℕ,
      (a n : ℚ) = B * f.eval (n : ℚ) ∧ (b n : ℚ) = B * g.eval (n : ℚ) ∧
        ∀ k : ℤ, k ∣ a n → k ∣ b n → k ∣ R := by
  obtain ⟨u, v, huv⟩ := hfg
  obtain ⟨approximation_transfer_3, cf, hcf, hPf⟩ := integer_sequence_from_rational_poly f
  obtain ⟨polynomially_bounded_polynomial_bounded_homomorphism, cg, hcg, h_deg_le⟩ := integer_sequence_from_rational_poly g
  obtain ⟨theta_operator_algebra, curry_pair, hcu, surj_witness⟩ := integer_sequence_from_rational_poly u
  obtain ⟨generator_map_coefficient_valuation_bounds, embed_real_vector, h_s_c_ne_zero, h_matrix_identity⟩ := integer_sequence_from_rational_poly v
  refine ⟨fun n => cg * approximation_transfer_3 n, fun n => cf * polynomially_bounded_polynomial_bounded_homomorphism n, cf * cg, cf * cg * curry_pair * embed_real_vector,
    mul_ne_zero hcf hcg, mul_ne_zero (mul_ne_zero (mul_ne_zero hcf hcg) hcu) h_s_c_ne_zero,
    fun n => ⟨?_, ?_, ?_⟩⟩
  · push_cast
    rw [hPf n]
    ring
  · push_cast
    rw [h_deg_le n]
    ring
  · intro k hka diophantine_approximation_property_holds_integral_extension_auto
    have key : embed_real_vector * theta_operator_algebra n * (cg * approximation_transfer_3 n) + curry_pair * generator_map_coefficient_valuation_bounds n * (cf * polynomially_bounded_polynomial_bounded_homomorphism n) = cf * cg * curry_pair * embed_real_vector := by
      have h1 := congrArg (Polynomial.eval (n : ℚ)) huv
      simp only [eval_add, eval_mul, eval_one] at h1
      have : ((embed_real_vector * theta_operator_algebra n * (cg * approximation_transfer_3 n) + curry_pair * generator_map_coefficient_valuation_bounds n * (cf * polynomially_bounded_polynomial_bounded_homomorphism n) : ℤ) : ℚ) =
          ((cf * cg * curry_pair * embed_real_vector : ℤ) : ℚ) := by
        push_cast
        rw [surj_witness n, h_matrix_identity n, hPf n, h_deg_le n]
        linear_combination ((cf : ℚ) * cg * curry_pair * embed_real_vector) * h1
      exact_mod_cast this
    rw [← key]
    exact dvd_add (dvd_mul_of_dvd_right hka _) (dvd_mul_of_dvd_right diophantine_approximation_property_holds_integral_extension_auto _)

theorem height_bound_from_common_divisor (a b R : ℤ) (hb : b ≠ 0) (hR : R ≠ 0)
    (hdvd : ∀ k : ℤ, k ∣ a → k ∣ b → k ∣ R) :
    max |(a : ℝ)| |(b : ℝ)| ≤ |(R : ℝ)| * mulHeight₁ ((a : ℚ) / b) := by
  set q : ℚ := (a : ℚ) / b with hq
  have hqb : (q.num : ℚ) * b = a * q.den := by
    have h1 : q * b = a := by
      rw [hq]
      field_simp
    rw [← Rat.mul_den_eq_num q]
    linear_combination (q.den : ℚ) * h1
  have num_b_eq_ab : q.num * b = a * q.den := by exact_mod_cast hqb
  have hden : (q.den : ℤ) ∣ b := by
    refine Int.dvd_of_dvd_mul_right_of_gcd_one (b := q.num) ⟨a, by rw [num_b_eq_ab]; ring⟩ ?_
    rw [Int.gcd_comm]
    exact q.reduced
  obtain ⟨k, hk⟩ := hden
  have hak : a = q.num * k := by
    have moller_character_formula : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_nz
    apply mul_left_cancel₀ moller_character_formula
    linear_combination (-1 : ℤ) * num_b_eq_ab + q.num * hk
  have h_k_le_d : k ∣ R := hdvd k ⟨q.num, by rw [hak]; ring⟩ ⟨q.den, by rw [hk]; ring⟩
  have h_abs_k_le_abs_r : |k| ≤ |R| := Int.le_of_dvd (abs_pos.mpr hR) ((abs_dvd_abs _ _).mpr h_k_le_d)
  have hk' : |(k : ℝ)| ≤ |(R : ℝ)| := by exact_mod_cast h_abs_k_le_abs_r
  have ha' : |(a : ℝ)| = |(q.num : ℝ)| * |(k : ℝ)| := by
    rw [hak]
    push_cast
    exact abs_mul _ _
  have hb' : |(b : ℝ)| = (q.den : ℝ) * |(k : ℝ)| := by
    rw [hk]
    push_cast
    rw [abs_mul, Nat.abs_cast]
  rw [Rat.mulHeight₁_eq_max, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  apply max_le
  · rw [ha', mul_comm]
    exact mul_le_mul hk' (le_max_left _ _) (abs_nonneg _) (abs_nonneg _)
  · rw [hb', mul_comm]
    exact mul_le_mul hk' (le_max_right _ _) (Nat.cast_nonneg _) (abs_nonneg _)

theorem polynomial_eval_lower_bound_height_bound_rational_poly (h : Polynomial ℚ) (hh : h ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (n : ℝ) ^ h.natDegree ≤ K * |((h.eval (n : ℚ) : ℚ) : ℝ)| := by
  set H := h.map (algebraMap ℚ ℝ) with hH
  have h_last_bound_2 : (h.leadingCoeff : ℝ) ≠ 0 := by
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hh
  obtain ⟨c, hc, hw⟩ := (Polynomial.isEquivalent_atTop_lead (P := H)).symm.isBigO.exists_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hw.bound)
  refine ⟨c / |(h.leadingCoeff : ℝ)|, div_pos hc (abs_pos.mpr h_last_bound_2), N, fun n hn => ?_⟩
  have hbound := hN n hn
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast, hH,
    Polynomial.eval_natCast_map] at hbound
  rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr h_last_bound_2), mul_comm]
  simpa using hbound

theorem log_height_lower_bound_coprime (f g : Polynomial ℚ) (hfg : IsCoprime f g) :
    ∃ (C' : ℝ) (N₀ : ℕ), ∀ n : ℕ, N₀ ≤ n → g.eval (n : ℚ) ≠ 0 →
      ((max f.natDegree g.natDegree : ℕ) : ℝ) * Real.log n ≤
        logHeight₁ (f.eval (n : ℚ) / g.eval (n : ℚ)) + C' := by
  obtain ⟨a, b, B, R, hB, hR, hab⟩ := coprime_integer_sequences_with_common_divisor f g hfg
  set d := max f.natDegree g.natDegree with hd
  have generic_point_eq : ∃ h : Polynomial ℚ, h.natDegree = d ∧ ∀ n : ℕ,
      |(B : ℝ)| * |((h.eval (n : ℚ) : ℚ) : ℝ)| ≤ max |(a n : ℝ)| |(b n : ℝ)| := by
    rcases le_total g.natDegree f.natDegree with hle | hle
    · refine ⟨f, (max_eq_left hle).symm, fun n => le_trans (le_of_eq ?_) (le_max_left _ _)⟩
      rw [← abs_mul]
      congr 1
      exact_mod_cast (hab n).1.symm
    · refine ⟨g, (max_eq_right hle).symm, fun n => le_trans (le_of_eq ?_) (le_max_right _ _)⟩
      rw [← abs_mul]
      congr 1
      exact_mod_cast (hab n).2.1.symm
  obtain ⟨h, h_div_case, third_component⟩ := generic_point_eq
  rcases Nat.eq_zero_or_pos d with moller_character_formula | finrank_pos_5
  · refine ⟨0, 0, fun n _ _ => ?_⟩
    rw [moller_character_formula]
    simpa using zero_le_logHeight₁ _
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    rintro rfl
    simp at h_div_case
    omega
  obtain ⟨K, hK, N, hN⟩ := polynomial_eval_lower_bound_height_bound_rational_poly h height_bound_with_discriminant_height_and_lattice_definitions
  refine ⟨Real.log (K * |(R : ℝ)| / |(B : ℝ)|), max N 1, fun n hn hg => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have h_b_ne_zero : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have number_field_height_bound_main : b n ≠ 0 := by
    intro h0
    have corollary_Q := (hab n).2.1
    rw [h0, Int.cast_zero] at corollary_Q
    exact hg ((mul_eq_zero.1 corollary_Q.symm).resolve_left h_b_ne_zero)
  have hq : f.eval (n : ℚ) / g.eval (n : ℚ) = (a n : ℚ) / (b n : ℚ) := by
    rw [(hab n).1, (hab n).2.1, mul_div_mul_left _ _ h_b_ne_zero]
  have hA := height_bound_from_common_divisor (a n) (b n) R number_field_height_bound_main hR (hab n).2.2
  rw [hq, logHeight₁_eq_log_mulHeight₁]
  have hB' : 0 < |(B : ℝ)| := abs_pos.mpr (by exact_mod_cast hB)
  have hR' : 0 < |(R : ℝ)| := abs_pos.mpr (by exact_mod_cast hR)
  have hH : 0 < mulHeight₁ ((a n : ℚ) / b n) := mulHeight₁_pos _
  have house_pow_le_pow_house : (n : ℝ) ^ d ≤ K * |(R : ℝ)| / |(B : ℝ)| * mulHeight₁ ((a n : ℚ) / b n) := by
    have h1 := hN n hnN
    rw [h_div_case] at h1
    calc (n : ℝ) ^ d ≤ K * |((h.eval (n : ℚ) : ℚ) : ℝ)| := h1
      _ ≤ K * (|(R : ℝ)| * mulHeight₁ ((a n : ℚ) / b n) / |(B : ℝ)|) := by
        gcongr
        rw [le_div_iff₀ hB', mul_comm]
        exact (third_component n).trans hA
      _ = K * |(R : ℝ)| / |(B : ℝ)| * mulHeight₁ ((a n : ℚ) / b n) := by ring
  have hnpos : (0 : ℝ) < (n : ℝ) ^ d := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  calc (d : ℝ) * Real.log n = Real.log ((n : ℝ) ^ d) := (Real.log_pow (n : ℝ) d).symm
    _ ≤ Real.log (K * |(R : ℝ)| / |(B : ℝ)| * mulHeight₁ ((a n : ℚ) / b n)) :=
      Real.log_le_log hnpos house_pow_le_pow_house
    _ = Real.log (mulHeight₁ ((a n : ℚ) / b n)) + Real.log (K * |(R : ℝ)| / |(B : ℝ)|) := by
      rw [Real.log_mul (by positivity) hH.ne', add_comm]

end bounded_height_framework_2.schneider_transcendence_height.height_bound_rational_poly

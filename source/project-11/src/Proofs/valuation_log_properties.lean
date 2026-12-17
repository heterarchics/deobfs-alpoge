import Proofs.valuation_ratio_axioms

section

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_ratio_properties

open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

theorem valuation_mul_valuation_ratio_properties (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (y * y') = number_field_height_closure.height_one_valuation_log w y + number_field_height_closure.height_one_valuation_log w y' := by
  unfold number_field_height_closure.height_one_valuation_log
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

theorem valuation_log_div (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (y / y') = number_field_height_closure.height_one_valuation_log w y - number_field_height_closure.height_one_valuation_log w y' := by
  have h := valuation_mul_valuation_ratio_properties w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

theorem valuation_pow_valuation_ratio_properties (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (y : L) (n : ℕ) : number_field_height_closure.height_one_valuation_log w (y ^ n) = n *
    number_field_height_closure.height_one_valuation_log w y := by
  unfold number_field_height_closure.height_one_valuation_log
  rw [map_pow, WithZero.log_pow]
  ring

theorem valuation_neg_valuation_ratio_properties (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (y : L) : number_field_height_closure.height_one_valuation_log w (-y) =
    number_field_height_closure.height_one_valuation_log w y := by
  unfold number_field_height_closure.height_one_valuation_log
  rw [Valuation.map_neg]

theorem valuation_le_one_iff_nonneg_valuation_ratio_properties (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ number_field_height_closure.height_one_valuation_log w y) ∧ (w.valuation L y = 1 ↔
        number_field_height_closure.height_one_valuation_log w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold number_field_height_closure.height_one_valuation_log
  refine ⟨?_, ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem valuation_of_coprime_is_one_valuation_ratio_properties {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw :
    number_field_height_closure.prime_in_valuation_ideal w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem valuation_log_of_natural_positive {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) : 0 <
    number_field_height_closure.height_one_valuation_log w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  obtain ⟨h1, h2⟩ := valuation_le_one_iff_nonneg_valuation_ratio_properties w (Nat.cast_ne_zero.2 hw.1.ne_zero)
  exact (h1.1 hlt.le).lt_of_ne fun h ↦ hlt.ne (h2.2 h.symm)

theorem valuation_of_coprime_nat_zero {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q)
    {m : ℕ} (hm : ¬ q ∣ m) :
    number_field_height_closure.height_one_valuation_log w (m : L) = 0 := by
  have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm (dvd_zero q))
  refine (valuation_le_one_iff_nonneg_valuation_ratio_properties w hm0).2.1 ?_
  exact_mod_cast valuation_of_coprime_is_one_valuation_ratio_properties hw (u := m) (by exact_mod_cast hm)

theorem valuation_of_prime_eq_ramification_index {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) {n : ℕ}
    (hn : n ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (n : L) = padicValNat q n * number_field_height_closure.height_one_valuation_log w (q : L) := by
  have product_rule_arg : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h ↦ product_rule_arg (h ▸ dvd_zero q)
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
  rw [Nat.cast_mul, Nat.cast_pow, valuation_mul_valuation_ratio_properties w (pow_ne_zero _ zero_character_bounded_denominator) hm0, valuation_pow_valuation_ratio_properties,
    valuation_of_coprime_nat_zero hw product_rule_arg, Nat.factorization_def n hw.1, add_zero]

theorem valuation_of_int_eq_padic_valuation_ratio_properties {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) {m : ℤ}
    (hm : m ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (m : L) = padicValInt q m * number_field_height_closure.height_one_valuation_log w (q : L) := by
  have key : number_field_height_closure.height_one_valuation_log w (m : L) = number_field_height_closure.height_one_valuation_log w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h <;> conv_lhs => rw [h]
    · rw [Int.cast_natCast]
    · rw [Int.cast_neg, Int.cast_natCast, valuation_neg_valuation_ratio_properties]
  rw [key, valuation_of_prime_eq_ramification_index hw (Int.natAbs_ne_zero.2 hm)]
  rfl

theorem valuation_of_rat_eq_padic_valuation_ratio_properties {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q) {a : ℚ}
    (ha : a ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (a : L) = padicValRat q a * number_field_height_closure.height_one_valuation_log w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, valuation_log_div w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    valuation_of_int_eq_padic_valuation_ratio_properties hw hnum, valuation_of_prime_eq_ramification_index hw a.den_nz, padicValRat]
  ring

theorem integral_element_valuation_le_one_valuation_ratio_properties (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 :=
  w.valuation_le_one (⟨x, hx⟩ : 𝓞 L)

theorem valuation_axioms_holds : valuation_axioms_valuation_ratio_properties := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < number_field_height_closure.height_one_valuation_log w (q : L) := Int.cast_pos.2 (valuation_log_of_natural_positive hw)
  refine ⟨fun a ha ↦ ?_, fun y y' hy hy' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [number_field_height_closure.valuation_ratio, valuation_of_rat_eq_padic_valuation_ratio_properties hw ha, Int.cast_mul, mul_div_assoc, div_self
      hq.ne', mul_one]
  · rw [number_field_height_closure.valuation_ratio, number_field_height_closure.valuation_ratio, number_field_height_closure.valuation_ratio,
      valuation_mul_valuation_ratio_properties w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuation_le_one_iff_nonneg_valuation_ratio_properties w hy
    rw [h1, h2, number_field_height_closure.valuation_ratio, le_div_iff₀ hq, zero_mul, div_eq_zero_iff, or_iff_left
        hq.ne']
    constructor <;> norm_cast

theorem valuation_bound_on_units_valuation_ratio_properties_2 : valuation_bound_on_units_valuation_ratio_properties_3 := by
  intro L _ _ w q v y y' hw boolean_component_weight hyy' hy hy'
  have cons_le_sum_pairs : (v : L) ≠ 0 := Int.cast_ne_zero.2 boolean_component_weight
  have hy0 := left_ne_zero_of_mul_eq_one hyy'
  have h_y_ne_zero := right_ne_zero_of_mul_eq_one hyy'
  have hint : ∀ z : L, z ≠ 0 → IsIntegral ℤ ((v : L) * z) → 0 ≤ number_field_height_closure.height_one_valuation_log w (v : L) +
      number_field_height_closure.height_one_valuation_log w z :=
    fun z hz h ↦ valuation_mul_valuation_ratio_properties w cons_le_sum_pairs hz ▸
      (valuation_le_one_iff_nonneg_valuation_ratio_properties w (mul_ne_zero cons_le_sum_pairs hz)).1.1
        (integral_element_valuation_le_one_valuation_ratio_properties w h)
  have h1 := hint y hy0 hy
  have h2 := hint y' h_y_ne_zero hy'
  have h3 : number_field_height_closure.height_one_valuation_log w y + number_field_height_closure.height_one_valuation_log w y' = 0 := by
    rw [← valuation_mul_valuation_ratio_properties w hy0 h_y_ne_zero, hyy']
    simp [number_field_height_closure.height_one_valuation_log]
  rw [valuation_of_int_eq_padic_valuation_ratio_properties hw boolean_component_weight] at h1 h2
  have morphism_evaluation_at_points : |number_field_height_closure.height_one_valuation_log w y| ≤ (padicValInt q v : ℤ) * number_field_height_closure.height_one_valuation_log w (q : L) :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have hq : (0 : ℝ) < number_field_height_closure.height_one_valuation_log w (q : L) := Int.cast_pos.2 (valuation_log_of_natural_positive hw)
  rw [number_field_height_closure.valuation_ratio, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact_mod_cast morphism_evaluation_at_points

end multivariate_polynomial_homogeneous.valuation_ratio_properties

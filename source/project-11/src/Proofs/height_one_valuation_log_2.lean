import Proofs.indexed_family_valuation_defs
import Proofs.valuation_ratio_axioms

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.l_function_analytic.height_one_valuation_log_properties
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem valuation_mul_valuation_ratio_properties (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠
    0) :
    number_field_height_closure.height_one_valuation_log w (y * y') = number_field_height_closure.height_one_valuation_log w y + number_field_height_closure.height_one_valuation_log w y' := by
  unfold number_field_height_closure.height_one_valuation_log
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

private theorem valuation_log_div (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠
    0) :
    number_field_height_closure.height_one_valuation_log w (y / y') = number_field_height_closure.height_one_valuation_log w y - number_field_height_closure.height_one_valuation_log w y' := by
  have h := valuation_mul_valuation_ratio_properties w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

private theorem valuation_log_pow_height_one_valuation_log_properties (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (y : L) (n : ℕ) : number_field_height_closure.height_one_valuation_log w (y
    ^ n) = n * number_field_height_closure.height_one_valuation_log w y := by
  unfold number_field_height_closure.height_one_valuation_log
  rw [map_pow, WithZero.log_pow]
  ring

private theorem valuation_log_neg_height_one_valuation_log_properties (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) (y : L) : number_field_height_closure.height_one_valuation_log w (-y) =
    number_field_height_closure.height_one_valuation_log w y := by
  unfold number_field_height_closure.height_one_valuation_log
  rw [Valuation.map_neg]

private theorem valuation_le_one_iff_nonneg_valuation_ratio_properties (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ number_field_height_closure.height_one_valuation_log w y) ∧ (w.valuation L y = 1 ↔
        number_field_height_closure.height_one_valuation_log w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold number_field_height_closure.height_one_valuation_log
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  · constructor
    · intro h1
      simp [h1]
    · intro h0
      rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem valuation_log_of_natural_positive {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q)
    : 0 < number_field_height_closure.height_one_valuation_log w (q : L) := by
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 :=
        (w.valuation_lt_one_iff_mem _).2 hw.2
    simpa using h
  have h := valuation_le_one_iff_nonneg_valuation_ratio_properties w zero_character_bounded_denominator
  have h1 := h.1.1 hlt.le
  have h2 : number_field_height_closure.height_one_valuation_log w (q : L) ≠ 0 := fun h0 => hlt.ne (h.2.2 h0)
  omega

private theorem valuation_of_coprime_nat_zero {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw :
    number_field_height_closure.prime_in_valuation_ideal w q) {m : ℕ} (hm : ¬ q ∣ m) :
    number_field_height_closure.height_one_valuation_log w (m : L) = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero q)
  have hmem : (m : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    obtain ⟨a, b, hab⟩ :=
      (Nat.isCoprime_iff_coprime.2 (hw.1.coprime_iff_not_dvd.2 hm)).map (Int.castRingHom (𝓞 L))
    simp only [eq_intCast, Int.cast_natCast] at hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hw.2) (Ideal.mul_mem_left _ b hmem)
  have h1 : w.valuation L (m : L) = 1 := by
    have hle : w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    have hnlt : ¬ w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) < 1 :=
      fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)
    simp only [map_natCast] at hle hnlt
    exact le_antisymm hle (not_lt.1 hnlt)
  exact (valuation_le_one_iff_nonneg_valuation_ratio_properties w (Nat.cast_ne_zero.2 hm0)).2.1 h1

private theorem valuation_of_prime_eq_ramification_index {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q)
    {n : ℕ} (hn : n ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (n : L) = padicValNat q n * number_field_height_closure.height_one_valuation_log w (q : L) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have product_rule_arg : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h] at product_rule_arg
    exact product_rule_arg (dvd_zero q)
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← hsplit]
  rw [Nat.cast_mul, Nat.cast_pow, valuation_mul_valuation_ratio_properties w (pow_ne_zero _ zero_character_bounded_denominator) hm0, valuation_log_pow_height_one_valuation_log_properties,
    valuation_of_coprime_nat_zero hw product_rule_arg, Nat.factorization_def n hw.1, add_zero]

private theorem valuation_of_int_eq_padic_valuation_ratio_properties {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q)
    {m : ℤ} (hm : m ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (m : L) = padicValInt q m * number_field_height_closure.height_one_valuation_log w (q : L) := by
  have key : number_field_height_closure.height_one_valuation_log w (m : L) = number_field_height_closure.height_one_valuation_log w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, valuation_log_neg_height_one_valuation_log_properties]
  rw [key, valuation_of_prime_eq_ramification_index hw (Int.natAbs_ne_zero.2 hm)]
  rfl

private theorem valuation_of_rat_eq_padic_valuation_ratio_properties {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hw : number_field_height_closure.prime_in_valuation_ideal w q)
    {a : ℚ} (ha : a ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (a : L) = padicValRat q a * number_field_height_closure.height_one_valuation_log w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, valuation_log_div w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    valuation_of_int_eq_padic_valuation_ratio_properties hw hnum, valuation_of_prime_eq_ramification_index hw a.den_nz, padicValRat]
  ring

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.l_function_analytic.height_one_valuation_log_properties

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.l_function_analytic
open NumberField IsDedekindDomain height_one_valuation_log_properties

theorem valuation_axioms_hold_valuation_axioms : valuation_ratio_properties.valuation_axioms_valuation_ratio_properties := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < number_field_height_closure.height_one_valuation_log w (q : L) := Int.cast_pos.2 (valuation_log_of_natural_positive hw)
  refine ⟨fun a ha => ?_, fun y y' hy hy' => ?_, fun y hy => ?_⟩
  · unfold number_field_height_closure.valuation_ratio
    rw [valuation_of_rat_eq_padic_valuation_ratio_properties hw ha, Int.cast_mul, mul_div_assoc, div_self hq.ne', mul_one]
  · unfold number_field_height_closure.valuation_ratio
    rw [valuation_mul_valuation_ratio_properties w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuation_le_one_iff_nonneg_valuation_ratio_properties w hy
    unfold number_field_height_closure.valuation_ratio
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [le_div_iff₀ hq, zero_mul]
      constructor <;> intro h <;> exact_mod_cast h
    · rw [div_eq_zero_iff, or_iff_left hq.ne']
      constructor <;> intro h <;> exact_mod_cast h

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.l_function_analytic

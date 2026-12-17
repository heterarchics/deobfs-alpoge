module
public import Proofs.auxiliary_data_specialization

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.valuation_multiplicative_properties
open NumberField IsDedekindDomain bounded_height_framework_2.height_bound_implications.Core

variable {L : Type} [Field L] [NumberField L]

private theorem valuation_multiplicative_witt_coefficient_bounds (w : homogeneous_prime_annihilator L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    to_fin_conversion w (y * y') = to_fin_conversion w y + to_fin_conversion w y' := by
  unfold to_fin_conversion
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

private theorem valuation_quotient_witt_coefficient_bounds (w : homogeneous_prime_annihilator L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    to_fin_conversion w (y / y') = to_fin_conversion w y - to_fin_conversion w y' := by
  have h := valuation_multiplicative_witt_coefficient_bounds w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

private theorem valuation_power_witt_coefficient_bounds (w : homogeneous_prime_annihilator L) (y : L) (n : ℕ) : to_fin_conversion w (y ^ n) = n * to_fin_conversion w y := by
  unfold to_fin_conversion
  rw [map_pow, WithZero.log_pow]
  ring

private theorem valuation_negation_witt_coefficient_bounds (w : homogeneous_prime_annihilator L) (y : L) : to_fin_conversion w (-y) = to_fin_conversion w y := by
  unfold to_fin_conversion
  rw [Valuation.map_neg]

private theorem valuation_unit_characterization_witt_coefficient_bounds (w : homogeneous_prime_annihilator L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ to_fin_conversion w y) ∧ (w.valuation L y = 1 ↔ to_fin_conversion w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold to_fin_conversion
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  · constructor
    · intro h1
      simp [h1]
    · intro h0
      rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem valuation_of_prime_positive {w : homogeneous_prime_annihilator L} {q : ℕ} (hw : Over w q) : 0 < to_fin_conversion w (q : L) := by
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 := (w.valuation_lt_one_iff_mem _).2 hw.2
    simpa using h
  have h := valuation_unit_characterization_witt_coefficient_bounds w zero_character_bounded_denominator
  have h1 := h.1.1 hlt.le
  have h2 : to_fin_conversion w (q : L) ≠ 0 := fun h0 => hlt.ne (h.2.2 h0)
  omega

private theorem coprime_valuation_zero {w : homogeneous_prime_annihilator L} {q : ℕ} (hw : Over w q) {m : ℕ} (hm : ¬ q ∣ m) :
    to_fin_conversion w (m : L) = 0 := by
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
  exact (valuation_unit_characterization_witt_coefficient_bounds w (Nat.cast_ne_zero.2 hm0)).2.1 h1

private theorem valuation_nat_eq_padic_times_val_q {w : homogeneous_prime_annihilator L} {q : ℕ} (hw : Over w q) {n : ℕ} (hn : n ≠ 0) :
    to_fin_conversion w (n : L) = padicValNat q n * to_fin_conversion w (q : L) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have product_rule_arg : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h] at product_rule_arg
    exact product_rule_arg (dvd_zero q)
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← hsplit]
  rw [Nat.cast_mul, Nat.cast_pow, valuation_multiplicative_witt_coefficient_bounds w (pow_ne_zero _ zero_character_bounded_denominator) hm0, valuation_power_witt_coefficient_bounds,
    coprime_valuation_zero hw product_rule_arg, Nat.factorization_def n hw.1, add_zero]

private theorem padic_val_int_mul {w : homogeneous_prime_annihilator L} {q : ℕ} (hw : Over w q) {m : ℤ} (hm : m ≠ 0) :
    to_fin_conversion w (m : L) = padicValInt q m * to_fin_conversion w (q : L) := by
  have key : to_fin_conversion w (m : L) = to_fin_conversion w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, valuation_negation_witt_coefficient_bounds]
  rw [key, valuation_nat_eq_padic_times_val_q hw (Int.natAbs_ne_zero.2 hm)]
  rfl

private theorem padic_val_rat_mul {w : homogeneous_prime_annihilator L} {q : ℕ} (hw : Over w q) {a : ℚ} (ha : a ≠ 0) :
    to_fin_conversion w (a : L) = padicValRat q a * to_fin_conversion w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, valuation_quotient_witt_coefficient_bounds w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    padic_val_int_mul hw hnum, valuation_nat_eq_padic_times_val_q hw a.den_nz, padicValRat]
  ring

end bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.valuation_multiplicative_properties

namespace bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure
open NumberField IsDedekindDomain bounded_height_framework_2.height_bound_implications.Core valuation_multiplicative_properties

theorem valuation_axioms_main_theorem : bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence.valuation_axioms_witt_coefficient_bounds := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < to_fin_conversion w (q : L) := Int.cast_pos.2 (valuation_of_prime_positive hw)
  refine ⟨fun a ha => ?_, fun y y' hy hy' => ?_, fun y hy => ?_⟩
  · unfold fiber_over_set
    rw [padic_val_rat_mul hw ha, Int.cast_mul, mul_div_assoc, div_self hq.ne', mul_one]
  · unfold fiber_over_set
    rw [valuation_multiplicative_witt_coefficient_bounds w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := valuation_unit_characterization_witt_coefficient_bounds w hy
    unfold fiber_over_set
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [le_div_iff₀ hq, zero_mul]
      constructor <;> intro h <;> exact_mod_cast h
    · rw [div_eq_zero_iff, or_iff_left hq.ne']
      constructor <;> intro h <;> exact_mod_cast h

end bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure

import Proofs.height_one_valuation_isometry

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.valuation_transfer_main
open NumberField IsDedekindDomain

namespace valuation_padic_decomposition

variable {L : Type} [Field L] [NumberField L]

theorem valuation_mul_valuation_padic_decomposition (w : number_field_height_closure.height_one_spectrum_number_field_height_closure L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (a * b) =
    number_field_height_closure.height_one_valuation_log w a + number_field_height_closure.height_one_valuation_log w b := by
  unfold number_field_height_closure.height_one_valuation_log
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem valuation_of_coprime_nat_zero {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hq : number_field_height_closure.prime_in_valuation_ideal w q)
    {n : ℕ} (hn : ¬ q ∣ n) :
    number_field_height_closure.height_one_valuation_log w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map
        (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have complex_sign_to_zmod2 : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [number_field_height_closure.height_one_valuation_log, complex_sign_to_zmod2]

theorem valuation_of_nat_eq_padic_times_prime {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hq : number_field_height_closure.prime_in_valuation_ideal w q) {n : ℕ} (hn
    : n ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (n : L) = padicValNat q n * number_field_height_closure.height_one_valuation_log w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have house_pow_le_pow_house : number_field_height_closure.height_one_valuation_log w ((q : L) ^ k) = k * number_field_height_closure.height_one_valuation_log w (q : L) := by
    unfold number_field_height_closure.height_one_valuation_log
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, valuation_mul_valuation_padic_decomposition w (pow_ne_zero k zero_character_bounded_denominator) (Nat.cast_ne_zero.2 hm0), house_pow_le_pow_house,
    valuation_of_coprime_nat_zero hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem valuation_of_rat_eq_padic_times_prime {w : number_field_height_closure.height_one_spectrum_number_field_height_closure L} {q : ℕ} (hq : number_field_height_closure.prime_in_valuation_ideal w q) {r : ℚ} (hr
    : r ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (r : L) = padicValRat q r * number_field_height_closure.height_one_valuation_log w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : number_field_height_closure.height_one_valuation_log w (r.num : L) = number_field_height_closure.height_one_valuation_log w (r.num.natAbs : L) := by
    unfold number_field_height_closure.height_one_valuation_log
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have log_height_division_bound : number_field_height_closure.height_one_valuation_log w (r : L) = number_field_height_closure.height_one_valuation_log w (r.num : L) -
      number_field_height_closure.height_one_valuation_log w (r.den : L) := by
    rw [Rat.cast_def]
    unfold number_field_height_closure.height_one_valuation_log
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2
      (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [log_height_division_bound, habs, valuation_of_nat_eq_padic_times_prime hq hnum, valuation_of_nat_eq_padic_times_prime hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

variable [IsGalois ℚ L]

end valuation_padic_decomposition

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.valuation_transfer_main

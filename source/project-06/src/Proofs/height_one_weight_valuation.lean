module
public import Proofs.height_one_weighted_bounds

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma height_one_weight_zero_of_zero {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    valuation_log_at w (0 : L) = 0 := by
  simp [valuation_log_at]

private lemma height_one_weight_mul {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_log_at w (a * b) = valuation_log_at w a + valuation_log_at w b := by
  have ha' : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  simp only [valuation_log_at, map_mul, WithZero.log_mul ha' hb']
  ring

private lemma height_one_weight_pow {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (a : L) (k : ℕ) : valuation_log_at w (a ^ k) = k * valuation_log_at w a := by
  simp only [valuation_log_at, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma height_one_weight_ordering_valuation {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : valuation_log_at w b < valuation_log_at w a) : w.valuation L a < w.valuation L b := by
  have ha' : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  rw [← WithZero.log_lt_log ha' hb']
  simp only [valuation_log_at] at h
  omega

theorem height_one_weight_root_bound {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (P : Polynomial L) (hP : P.Monic) (B : ℝ) (hB : B ≤ 0)
    (hc : ∀ k < P.natDegree, ((P.natDegree - k : ℕ) : ℝ) * B ≤ valuation_log_at w (P.coeff k))
    (x : L) (hx : P.eval x = 0) : B ≤ valuation_log_at w x := by
  by_contra hlt
  push Not at hlt
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [height_one_weight_zero_of_zero] at hlt
    push_cast at hlt
    linarith
  have h_pow_ne_zero_4 : x ^ P.natDegree ≠ 0 := pow_ne_zero _ hx0
  have cons_le_sum_pairs : w.valuation L (x ^ P.natDegree) ≠ 0 := (Valuation.ne_zero_iff _).2 h_pow_ne_zero_4
  have hsum : P.eval x = ∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i + x ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul]
  have hxd : x ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i := by
    rw [hsum] at hx
    linear_combination hx
  have key : w.valuation L (∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i) <
      w.valuation L (x ^ P.natDegree) := by
    apply Valuation.map_sum_lt _ cons_le_sum_pairs
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, zero_mul, map_zero]
      exact zero_lt_iff.2 cons_le_sum_pairs
    · apply height_one_weight_ordering_valuation w (mul_ne_zero h0 (pow_ne_zero _ hx0)) h_pow_ne_zero_4
      rw [height_one_weight_mul w h0 (pow_ne_zero _ hx0), height_one_weight_pow, height_one_weight_pow]
      have h1 := hc i hi
      rw [Nat.cast_sub hi.le] at h1
      have hi' : (i : ℝ) < P.natDegree := by exact_mod_cast hi
      have hpos : (0 : ℝ) < P.natDegree - i := by linarith
      have h2 : ((P.natDegree : ℝ) - i) * (valuation_log_at w x : ℝ) < (P.natDegree - i) * B :=
        mul_lt_mul_of_pos_left hlt hpos
      have h3 : (P.natDegree : ℝ) * (valuation_log_at w x : ℝ) <
          (valuation_log_at w (P.coeff i) : ℝ) + i * (valuation_log_at w x : ℝ) := by
        nlinarith
      exact_mod_cast h3
  rw [hxd, Valuation.map_neg] at key
  exact lt_irrefl _ key

end valuation_height_bounds_3

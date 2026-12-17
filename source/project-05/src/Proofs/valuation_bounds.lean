module
public import Proofs.auxiliary_data_specialization

@[expose] public section

namespace bounded_height_framework.height_bound_implications.subalgebra_extension_existence

open NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core

variable {L : Type} [Field L] [NumberField L]

theorem height_one_spectrum_integer_not_in_ideal {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : (u : 𝓞 L) ∉ w.asIdeal := by
  intro hmem
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hw.1).coprime_iff_not_dvd.2 hu
  have h : ((a * q + b * u : ℤ) : 𝓞 L) ∈ w.asIdeal := by
    push_cast
    exact add_mem (Ideal.mul_mem_left _ _ hw.2) (Ideal.mul_mem_left _ _ hmem)
  rw [hab, Int.cast_one] at h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem non_divisible_int_valuation_one {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) {u : ℤ}
    (hu : ¬ (q : ℤ) ∣ u) : w.valuation L (u : L) = 1 := by
  rw [show (u : L) = algebraMap (𝓞 L) L (u : 𝓞 L) from (map_intCast _ _).symm,
    HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact height_one_spectrum_integer_not_in_ideal hw hu

theorem prime_valuation_lt_one {w : well_typed_assignment L} {q : ℕ} (hw : Over w q) : w.valuation L (q : L) < 1 := by
  rw [show (q : L) = algebraMap (𝓞 L) L (q : 𝓞 L) from (map_natCast _ _).symm,
    HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact hw.2

theorem valuation_integral_element_bounded (w : well_typed_assignment L) {x : L} (hx : IsIntegral ℤ x) :
    w.valuation L x ≤ 1 := by
  rw [show x = algebraMap (𝓞 L) L ⟨x, hx⟩ from rfl]
  exact w.valuation_le_one _

theorem valuation_product_bound_witt_coefficient_bounds {w : well_typed_assignment L} {q : ℕ} {v : ℤ} {y y' : L} (hw : Over w q) (boolean_component_weight : v ≠ 0)
    (hyy' : y * y' = 1) (hy : IsIntegral ℤ ((v : L) * y)) (hy' : IsIntegral ℤ ((v : L) * y')) :
    0 < to_fin_conversion w (q : L) ∧ |to_fin_conversion w y| ≤ (padicValInt q v : ℤ) * to_fin_conversion w (q : L) := by
  haveI : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := q) v
  have q_le_u : ¬ (q : ℤ) ∣ u := by
    rintro ⟨c, rfl⟩
    have hdvd : (q : ℤ) ^ (padicValInt q v + 1) ∣ v := ⟨c, hu.trans (by ring)⟩
    rcases (padicValInt_dvd_iff (padicValInt q v + 1) v).1 hdvd with h | h
    · exact boolean_component_weight h
    · omega
  have h_minimal_norm_2 : (v : L) = (q : L) ^ padicValInt q v * (u : L) := by
    have h := congrArg (fun t : ℤ => (t : L)) hu
    push_cast at h
    exact h
  have zero_character_bounded_denominator : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul_eq_one hyy')
  have h_y_ne_zero : w.valuation L y' ≠ 0 := (Valuation.ne_zero_iff _).2 (right_ne_zero_of_mul_eq_one hyy')
  have h_pow_nonneg_4 : w.valuation L (q : L) ^ padicValInt q v ≠ 0 := pow_ne_zero _ zero_character_bounded_denominator
  have h_good_hypotheses_3 : w.valuation L (v : L) = w.valuation L (q : L) ^ padicValInt q v := by
    rw [h_minimal_norm_2, map_mul, map_pow, non_divisible_int_valuation_one hw q_le_u, mul_one]
  have hb : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one, WithZero.log_lt_log zero_character_bounded_denominator one_ne_zero]
    exact prime_valuation_lt_one hw
  have key : ∀ z : L, w.valuation L z ≠ 0 → IsIntegral ℤ ((v : L) * z) →
      (padicValInt q v : ℤ) * WithZero.log (w.valuation L (q : L)) + WithZero.log (w.valuation L z) ≤ 0 := by
    intro z hz hint
    have h1 := valuation_integral_element_bounded w hint
    rw [map_mul, h_good_hypotheses_3] at h1
    rw [← WithZero.log_le_log (mul_ne_zero h_pow_nonneg_4 hz) one_ne_zero, WithZero.log_one,
      WithZero.log_mul h_pow_nonneg_4 hz, WithZero.log_pow, nsmul_eq_mul] at h1
    exact h1
  have h1 := key y hy0 hy
  have h2 := key y' h_y_ne_zero hy'
  have h3 : WithZero.log (w.valuation L y) + WithZero.log (w.valuation L y') = 0 := by
    rw [← WithZero.log_mul hy0 h_y_ne_zero, ← map_mul, hyy', map_one, WithZero.log_one]
  unfold to_fin_conversion
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem unit_p_adic_valuation_bound_holds : unit_p_adic_valuation_bound := by
  intro L _ _ w q v y y' hw boolean_component_weight hyy' hy hy'
  obtain ⟨hq, hle⟩ := valuation_product_bound_witt_coefficient_bounds hw boolean_component_weight hyy' hy hy'
  have q_ne_zero_x : (0 : ℝ) < (to_fin_conversion w (q : L) : ℝ) := by exact_mod_cast hq
  unfold normalized_valuation_ratio_core_diophantine_approximation
  rw [abs_div, abs_of_pos q_ne_zero_x, div_le_iff₀ q_ne_zero_x]
  exact_mod_cast hle

end bounded_height_framework.height_bound_implications.subalgebra_extension_existence

module
public import Proofs.height_valuation_bounds_2

@[expose] public section

namespace number_field_height_valuation_bounds

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

variable (v : HeightOneSpectrum (𝓞 F))

theorem height_one_spectrum_zero_eq_zero : valuation_log_at v (0 : F) = 0 := by
  simp [valuation_log_at]

theorem valuation_nonzero_iff_number_field_height_valuation_bounds {x : F} (hx : x ≠ 0) : valuation_log_at v x ≠ 0 ↔ v.valuation F x ≠ 1 := by
  have boolean_component_weight : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold valuation_log_at
  rw [ne_eq, neg_eq_zero, not_iff_not]
  constructor
  · intro h
    rw [← WithZero.exp_log boolean_component_weight, h, WithZero.exp_zero]
  · intro h
    rw [h, WithZero.log_one]

theorem valuation_mul_valuation_height_bounds_5 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_log_at v (x * y) = valuation_log_at v x + valuation_log_at v y := by
  unfold valuation_log_at
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy),
    neg_add]

theorem valuation_of_divisor {n m k : ℕ} (hn : (n : 𝓞 F) ∉ v.asIdeal) (hm : m ∣ n ^ k) :
    valuation_log_at v (m : F) = 0 := by
  have hm' : (m : 𝓞 F) ∉ v.asIdeal := by
    intro h
    have hdvd : (m : 𝓞 F) ∣ (n : 𝓞 F) ^ k := by
      rw [← Nat.cast_pow]
      exact Nat.cast_dvd_cast hm
    exact hn (v.isPrime.mem_of_pow_mem k (Ideal.mem_of_dvd _ hdvd h))
  unfold valuation_log_at
  rw [← map_natCast (algebraMap (𝓞 F) F) m, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.2 hm', WithZero.log_one, neg_zero]

theorem valuation_of_nonunit_lower_bound {n : ℕ} (quadratic_form_real_part_nonnegativity : n ≠ 0) (hn : (n : 𝓞 F) ∈ v.asIdeal) :
    1 ≤ valuation_log_at v (n : F) := by
  have h_nonneg_cast : (n : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 quadratic_form_real_part_nonnegativity
  have hlt : v.intValuation (n : 𝓞 F) < 1 := (v.intValuation_lt_one_iff_mem _).2 hn
  have kernel_nonzero : v.intValuation (n : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ h_nonneg_cast
  have nonvanishing_log_representation : WithZero.log (v.intValuation (n : 𝓞 F)) < 0 :=
    (WithZero.log_lt_iff_lt_exp kernel_nonzero).2 (by rwa [WithZero.exp_zero])
  unfold valuation_log_at
  rw [← map_natCast (algebraMap (𝓞 F) F) n, HeightOneSpectrum.valuation_of_algebraMap]
  omega

theorem valuation_neg_one_step_invariant {x : F} (hx : valuation_log_at v x < 0) : valuation_log_at v (x - 1) = valuation_log_at v x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [valuation_log_at] at hx
  have boolean_component_weight : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hgt : 1 < v.valuation F x := by
    have h0 : (0 : ℤ) < WithZero.log (v.valuation F x) := by
      unfold valuation_log_at at hx
      omega
    simpa using (WithZero.lt_log_iff_exp_lt boolean_component_weight).1 h0
  unfold valuation_log_at
  rw [Valuation.map_sub_eq_of_lt_left _ (by rwa [map_one])]

theorem valuation_pos_one_step_zero {x : F} (hx : 0 < valuation_log_at v x) : valuation_log_at v (x - 1) = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [valuation_log_at] at hx
  have boolean_component_weight : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hlt : v.valuation F x < 1 := by
    have h0 : WithZero.log (v.valuation F x) < (0 : ℤ) := by
      unfold valuation_log_at at hx
      omega
    simpa using (WithZero.log_lt_iff_lt_exp boolean_component_weight).1 h0
  unfold valuation_log_at
  rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one, WithZero.log_one,
    neg_zero]

theorem valuation_nonneg_one_step_nonneg {x : F} (hx : 0 ≤ valuation_log_at v x) : 0 ≤ valuation_log_at v (x - 1) := by
  have hle : v.valuation F x ≤ 1 := by
    have h0 : WithZero.log (v.valuation F x) ≤ (0 : ℤ) := by
      unfold valuation_log_at at hx
      omega
    simpa using WithZero.le_exp_of_log_le h0
  have hle' : v.valuation F (x - 1) ≤ 1 :=
    Valuation.map_sub_le _ hle (by rw [map_one])
  unfold valuation_log_at
  rw [Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (v.valuation F (x - 1)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using hle')

theorem finite_place_formula_number_field_height_valuation_bounds {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-valuation_log_at v x) := by
  have boolean_component_weight : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight,
    WithZero.toAdd_unzero_eq_log boolean_component_weight]
  simp [valuation_log_at]

end number_field_height_valuation_bounds

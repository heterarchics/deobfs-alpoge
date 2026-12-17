import Proofs.scalar_extension_lattices

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module NumberField.mixedEmbedding height_bound_monomial_system
open scoped nonZeroDivisors

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma minkowski_bound_unit_scaling (I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ) :
    minkowskiBound 𝔽 I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽)) *
      minkowskiBound 𝔽 1 := by
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mul_assoc]

private noncomputable def minkowski_bound_plus_one (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : ℝ :=
  (minkowskiBound 𝔽 1).toReal + 1

private lemma minkowski_bound_plus_one_at_least_one : 1 ≤ minkowski_bound_plus_one 𝔽 := by
  unfold minkowski_bound_plus_one
  linarith [ENNReal.toReal_nonneg (a := minkowskiBound 𝔽 1)]

private lemma norm_of_nonzero_integer_ge_one {x : 𝓞 𝔽} (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs h
  exact_mod_cast this

private lemma exists_nonzero_multiple_with_bounded_house {x : 𝓞 𝔽} (hx : x ≠ 0) :
    ∃ y : 𝓞 𝔽, y ≠ 0 ∧ x ∣ y ∧
      house (y : 𝔽) ≤ (minkowski_bound_plus_one 𝔽 * |((Algebra.norm ℤ x : ℤ) : ℝ)|) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) := by
  classical
  set N : ℝ := |((Algebra.norm ℤ x : ℤ) : ℝ)| with card_def_2
  have hN : 1 ≤ N := norm_of_nonzero_integer_ge_one hx
  set M := minkowski_bound_plus_one 𝔽
  have hM : 1 ≤ M := minkowski_bound_plus_one_at_least_one
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  set t : ℝ := (M * N) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) with t_def
  have height_of_finite_family_nonneg : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ finrank ℚ 𝔽 = M * N := by
    rw [t_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one]
  have hx' : ((x : 𝔽)) ≠ 0 := by exact_mod_cast hx
  let I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton _ (x : 𝔽)) (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hx')
  have habs : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽) : ℚ) : ℝ) = N := by
    rw [Units.val_mk0, FractionalIdeal.absNorm_span_singleton, ← Algebra.coe_norm_int, card_def_2]
    push_cast
    rfl
  have hvol : minkowskiBound 𝔽 I < MeasureTheory.volume (convexBodyLT 𝔽 fun _ => t.toNNReal) := by
    rw [minkowski_bound_unit_scaling, convexBodyLT_volume, habs, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.toNNReal_pow height_of_finite_family_nonneg, htd]
    have hB : minkowskiBound 𝔽 1 ≠ ⊤ := (minkowskiBound_lt_top 𝔽 1).ne
    calc ENNReal.ofReal N * minkowskiBound 𝔽 1 = ENNReal.ofReal (N * (minkowskiBound 𝔽 1).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal (M * N) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : M = (minkowskiBound 𝔽 1).toReal + 1 := rfl
          rw [this]
          nlinarith
      _ = 1 * ((M * N).toNNReal : ENNReal) := by rw [one_mul]; rfl
      _ ≤ (convexBodyLTFactor 𝔽 : ENNReal) * ((M * N).toNNReal : ENNReal) := by
          gcongr
          exact_mod_cast one_le_convexBodyLTFactor 𝔽
  obtain ⟨y, hyI, hy0, hyw⟩ := exists_ne_zero_mem_ideal_lt 𝔽 I hvol
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hyI
  obtain ⟨z, rfl⟩ := hyI
  have hzx : ((z * x : 𝓞 𝔽) : 𝔽) = z • (x : 𝔽) := by
    rw [Algebra.smul_def]; rfl
  refine ⟨z * x, ?_, dvd_mul_left x z, ?_⟩
  · intro h
    apply hy0
    rw [← hzx, h]
    rfl
  · rw [hzx, house, canonicalEmbedding.norm_le_iff]
    intro φ
    have := hyw (InfinitePlace.mk φ)
    rw [InfinitePlace.apply, Real.coe_toNNReal _ height_of_finite_family_nonneg] at this
    exact this.le

private lemma additive_map_on_powers (χ : 𝓞 𝔽 → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {a : 𝓞 𝔽} (ha : a ≠ 0) : ∀ k : ℕ, χ (a ^ k) = k * χ a
  | 0 => by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
  | k + 1 => by
      rw [pow_succ, hmul _ _ (pow_ne_zero k ha) ha, additive_map_on_powers χ hmul ha k]
      push_cast
      ring

private lemma eq_log_abs_valuation_log_abs_bounds {q : ℤ} (hq : (1 : ℝ) ≤ |(q : ℝ)|) : negation_vector q = Real.log |(q : ℝ)| := by
  rw [negation_vector, max_eq_right hq]

private lemma bounded_additive_map_upper_bound (χ : 𝓞 𝔽 → ℝ) (c C : ℝ) (hc : 0 ≤ c)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * log_house a + C) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    χ a ≤ c * local_height_weight a := by
  set d : ℝ := (finrank ℚ 𝔽 : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  set N : ℝ := |((Algebra.norm ℤ a : ℤ) : ℝ)|
  have hN : 1 ≤ N := norm_of_nonzero_integer_ge_one ha
  set M := minkowski_bound_plus_one 𝔽
  have hM : 1 ≤ M := minkowski_bound_plus_one_at_least_one
  have nonvanishing_log_representation : local_height_weight a = Real.log N / d := by
    rw [local_height_weight, eq_log_abs_valuation_log_abs_bounds hN]
  set K : ℝ := c * Real.log M / d + C
  have key : ∀ k : ℕ, (k : ℝ) * (χ a - c * (Real.log N / d)) ≤ K := by
    intro k
    obtain ⟨y, hy0, ⟨z, hz⟩, hy⟩ := exists_nonzero_multiple_with_bounded_house (pow_ne_zero k ha)
    have norm_nonneg_z : z ≠ 0 := by rintro rfl; exact hy0 (by rw [hz, mul_zero])
    have h1 : (k : ℝ) * χ a ≤ χ y := by
      rw [hz, hmul _ _ (pow_ne_zero k ha) norm_nonneg_z, additive_map_on_powers χ hmul ha k]
      linarith [(homogeneous_poly_eval_bound_galois_valuation_analytic_structure z norm_nonneg_z).1]
    have h_cast_left : |((Algebra.norm ℤ (a ^ k) : ℤ) : ℝ)| = N ^ k := by
      rw [map_pow]; push_cast; rw [abs_pow]
    rw [h_cast_left] at hy
    have hMN : 0 < M * N ^ k := by positivity
    have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ (M * N ^ k) ^ d⁻¹ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hN)) (inv_nonneg.2 hd.le)
    have h2 : log_house y ≤ (Real.log M + k * Real.log N) / d := by
      rw [log_house]
      calc Real.log (max 1 (house (y : 𝔽))) ≤ Real.log ((M * N ^ k) ^ d⁻¹) :=
            Real.log_le_log (by positivity) (max_le house_one_le_one_house_function_and_theta_polynomials hy)
        _ = (Real.log M + k * Real.log N) / d := by
            rw [Real.log_rpow hMN, Real.log_mul (by positivity) (by positivity), Real.log_pow]
            field_simp
    have h3 := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure y hy0).2
    have h4 : c * log_house y ≤ c * ((Real.log M + k * Real.log N) / d) := mul_le_mul_of_nonneg_left h2 hc
    have : c * ((Real.log M + k * Real.log N) / d) = c * Real.log M / d + k * (c * (Real.log N / d)) := by
      field_simp
    nlinarith
  rw [nonvanishing_log_representation]
  by_contra hlt
  push Not at hlt
  set ε := χ a - c * (Real.log N / d)
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  have := key k
  rw [div_lt_iff₀ hε] at hk
  linarith

theorem quasi_character_uniqueness_holds : quasi_character_uniqueness := by
  intro 𝔽 _ _ χ c C hc hmul homogeneous_poly_eval_bound_galois_valuation_analytic_structure hint a ha
  set n : ℤ := Algebra.norm ℤ a with hn
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := norm_of_nonzero_integer_ge_one ha
  set d : ℕ := finrank ℚ 𝔽 with hd
  have finrank_pos_3 : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ : a ∣ (n : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have corollary_Q : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hb
    exact quadratic_form_real_part_nonnegativity hb
  have hnb : Algebra.norm ℤ b = n ^ (d - 1) := by
    have h := congrArg (Algebra.norm ℤ) hb
    rw [map_mul, ← hn, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank] at h
    have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos finrank_pos_3).symm
    rw [← hd, hd', pow_succ'] at h
    exact (mul_left_cancel₀ quadratic_form_real_part_nonnegativity h).symm
  have hsum : χ a + χ b = c * Real.log |(n : ℝ)| := by
    rw [← hmul a b ha corollary_Q, ← hb, hint n quadratic_form_real_part_nonnegativity, eq_log_abs_valuation_log_abs_bounds hN]
  have additive_map_bound := bounded_additive_map_upper_bound χ c C hc hmul homogeneous_poly_eval_bound_galois_valuation_analytic_structure corollary_Q
  have h_upper_bound_4 := bounded_additive_map_upper_bound χ c C hc hmul homogeneous_poly_eval_bound_galois_valuation_analytic_structure ha
  have hlb : local_height_weight b = (((d - 1 : ℕ) : ℝ) * Real.log |(n : ℝ)|) / d := by
    rw [local_height_weight, hnb, eq_log_abs_valuation_log_abs_bounds (by push_cast; rw [abs_pow]; exact one_le_pow₀ hN)]
    push_cast
    rw [abs_pow, Real.log_pow]
  have hla : local_height_weight a = Real.log |(n : ℝ)| / d := by
    rw [local_height_weight, ← hn, eq_log_abs_valuation_log_abs_bounds hN]
  rw [hlb] at additive_map_bound
  rw [hla] at h_upper_bound_4 ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast finrank_pos_3
  have hcast : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at additive_map_bound
  have e1 : c * ((((d : ℝ) - 1) * Real.log |(n : ℝ)|) / d) = c * Real.log |(n : ℝ)| - c * (Real.log |(n : ℝ)| / d) := by
    field_simp
  apply le_antisymm h_upper_bound_4
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski

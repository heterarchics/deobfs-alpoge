module
public import Proofs.integral_element_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework_2
open NumberField Module

lemma house_bound_from_infinite_places_bounded_height_framework {F : Type} [Field F] [NumberField F] (x : F) (X : ℝ) (hX : 0 ≤ X)
    (h : ∀ w : InfinitePlace F, w x ≤ X) : house x ≤ X := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hX).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

lemma minkowski_bound_one (F : Type) [Field F] [NumberField F] :
    mixedEmbedding.minkowskiBound F 1 ≤
      ((NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F : NNReal) : ENNReal) := by
  rw [mixedEmbedding.minkowskiBound, mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
    Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, mixedEmbedding.volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  gcongr
  calc _ ≤ (1 : ENNReal) * _ := by
        gcongr
        exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.2 one_le_two)
    _ = _ := one_mul _

lemma exists_integral_generator_with_small_house (F : Type) [Field F] [NumberField F] :
    ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      house (θ : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
  set B : NNReal := NNReal.sqrt ‖discr F‖₊ * 2 ^ finrank ℚ F + 1 with hB
  have h_b_le_c_n : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 1 := by
    simp only [hB, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_one, NNReal.coe_ofNat,
      Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hB0 : (0 : ℝ) ≤ B := B.2
  have hlt : mixedEmbedding.minkowskiBound F 1 < (B : ENNReal) :=
    lt_of_le_of_lt (minkowski_bound_one F) (ENNReal.coe_lt_coe.2 (lt_add_one _))
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  suffices h : ∃ θ : 𝓞 F, IntermediateField.adjoin ℚ {(θ : F)} = ⊤ ∧
      ∀ w : InfinitePlace F, w (θ : F) ≤ (B : ℝ) + 1 by
    obtain ⟨θ, h1, h2⟩ := h
    refine ⟨θ, h1, ?_⟩
    have := house_bound_from_infinite_places_bounded_height_framework (θ : F) ((B : ℝ) + 1) (by linarith) h2
    rw [h_b_le_c_n] at this; linarith
  rcases InfinitePlace.isReal_or_isComplex w₀ with h | h
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isReal F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLTFactor F))))
    refine ⟨θ, h1, fun w => ?_⟩
    have hm : max B 1 = B := max_eq_left (le_add_of_nonneg_left (by positivity))
    have := h2 w
    rw [hm] at this
    linarith
  · obtain ⟨θ, h1, h2⟩ := mixedEmbedding.exists_primitive_element_lt_of_isComplex F h (B := B)
      (lt_of_lt_of_le hlt (le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2
        (mixedEmbedding.one_le_convexBodyLT'Factor F))))
    refine ⟨θ, h1, fun w => (h2 w).le.trans ?_⟩
    calc Real.sqrt (1 + (B : ℝ) ^ 2) ≤ Real.sqrt (((B : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (B : ℝ) + 1 := Real.sqrt_sq (by linarith)

lemma log_max_one_bound (d : ℕ) (A h : ℝ) (hA : 1 ≤ A) (hh : h ≤ Real.sqrt A * 2 ^ d + 2) :
    Real.log (max 1 h) ≤ 2 * (d + 1) * (1 + Real.log A) := by
  have h_derivation_kernel : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hS : Real.sqrt A ≤ A := by
    calc Real.sqrt A ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = A := Real.sqrt_sq (by linarith)
  have hM : max 1 h ≤ 2 ^ (d + 2) * A := by
    have e : (2 : ℝ) ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add]; norm_num; ring
    rw [e]
    refine max_le (by nlinarith) ?_
    nlinarith
  have nonvanishing_log_representation : Real.log (max 1 h) ≤ Real.log (2 ^ (d + 2) * A) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hM
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow] at nonvanishing_log_representation
  have path_extension_with_constraints : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have h_log_two : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  push_cast at nonvanishing_log_representation
  nlinarith [mul_nonneg moller_character_formula hL, mul_le_mul_of_nonneg_left path_extension_with_constraints (by linarith : (0 : ℝ) ≤ (d : ℝ) + 2)]

theorem exists_integral_element_small_house_bounded_height_framework_3 : exists_integral_element_small_house_bounded_height_framework_2 := by
  intro F _ _ d hd
  obtain ⟨θ, h1, h2⟩ := exists_integral_generator_with_small_house F
  rw [hd] at h2
  refine ⟨θ, ?_, ?_⟩
  · rw [← hd]
    exact (Field.primitive_element_iff_minpoly_natDegree_eq _ _).1 h1
  · have hA : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    unfold minkowski_bound_base
    exact log_max_one_bound d _ _ hA h2

end bounded_height_framework_2

module
public import Proofs.elliptic_integral_points

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_4.heights_valuations_kahler


private theorem finite_place_extension_exponent {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (w : FinitePlace K) :
    ∃ (W : FinitePlace L) (n : ℕ), n ≠ 0 ∧ ∀ z : K, W (algebraMap K L z) = w z ^ n := by
  obtain ⟨P, p_eq_maximal_ideal, hP⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) w.maximalIdeal.asIdeal
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot P
  let Q : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨P, p_eq_maximal_ideal.isPrime, hP0⟩
  have hQ : Q.asIdeal.LiesOver w.maximalIdeal.asIdeal := hP
  refine ⟨FinitePlace.equivHeightOneSpectrum.symm Q,
    Q.asIdeal.ramificationIdx (𝓞 K) * Q.asIdeal.inertiaDeg (𝓞 K),
    (mul_pos (Q.asIdeal.ramificationIdx_pos (𝓞 K)) (Q.asIdeal.inertiaDeg_pos (𝓞 K))).ne', fun z => ?_⟩
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w.maximalIdeal Q z]
  congr 1
  exact congrArg (fun v : FinitePlace K => v z) (FinitePlace.mk_maximalIdeal w)

theorem finite_place_extension_integral {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (w : FinitePlace K) : ∃ W : FinitePlace L, ∀ z : K, W (algebraMap K L z) ≤ 1 ↔ w z ≤ 1 := by
  obtain ⟨W, n, hn, hW⟩ := finite_place_extension_exponent (L := L) w
  exact ⟨W, fun z => by rw [hW, pow_le_one_iff_of_nonneg (apply_nonneg w z) hn]⟩

theorem integral_point_valuation_bound {F : Type} [Field F] [NumberField F] (K : IntermediateField ℚ F) {a b c x u : F}
    (h : integral_point_condition_integral_point_heights a b c x) {a' b' c' x' : K} (ha : (a' : F) = u ^ 4 * a) (hb : (b' : F) = u ^ 6 * b)
    (hc : (c' : F) = c) (hx : (x' : F) = u ^ 2 * x) (w : FinitePlace K) (reduction_coordinate_height_dichotomy : w 6 = 1) (hc' : w c' = 1)
    (ha' : w a' ≤ 1) (hb' : w b' ≤ 1) (hΔ : w (4 * a' ^ 3 + 27 * b' ^ 2) = 1) : w x' ≤ 1 := by
  obtain ⟨W, n, hn, hW⟩ := finite_place_extension_exponent (L := F) w
  have hW' : ∀ z : K, W (z : F) = w z ^ n := hW
  have key := h W u
  rw [← hc, ← ha, ← hb, ← hx] at key
  have hnum (m : ℕ) [m.AtLeastTwo] : ((OfNat.ofNat m : K) : F) = OfNat.ofNat m :=
    map_ofNat (algebraMap K F) m
  have nonzero_weight_existence_main_implication_chains_2 : (6 : F) = ((6 : K) : F) := (hnum 6).symm
  have h_deficiency_eq_3 : u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) = ((4 * a' ^ 3 + 27 * b' ^ 2 : K) : F) := by
    push_cast; rw [hnum, hnum, ha, hb]; ring
  rw [nonzero_weight_existence_main_implication_chains_2, hW', reduction_coordinate_height_dichotomy, one_pow, hW', hc', one_pow, hW', hW', h_deficiency_eq_3, hW', hΔ, one_pow, hW'] at key
  exact (pow_le_one_iff_of_nonneg (apply_nonneg w x') hn).mp
    (key rfl rfl (pow_le_one₀ (apply_nonneg w a') ha') (pow_le_one₀ (apply_nonneg w b') hb') rfl)

end valuation_height_bounds_4.Integral

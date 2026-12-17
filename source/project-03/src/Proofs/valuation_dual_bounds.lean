module
public import Proofs.dual_valuation_props
public import Proofs.simultaneous_algebraicity
public import Proofs.covering_lemma_base_change
public import Proofs.height_one_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
namespace valuation_bounds_2
open Module NumberField IsDedekindDomain smooth_frame_approximation_height_bounds
open scoped NNReal ENNReal nonZeroDivisors

theorem mul_eq_one_le_one_not_lt_one {x y : WithZero (Multiplicative ℤ)} (h : x * y = 1) (hy : y ≤ 1) : ¬ x < 1 := by
  intro hx
  have h' : x * y ≤ x * 1 := mul_le_mul' le_rfl hy
  rw [h, mul_one] at h'
  exact lt_irrefl _ (h'.trans_lt hx)

theorem mul_eq_one_le_one_imp_le_one {x y : WithZero (Multiplicative ℤ)} (h : x * y = 1) (hx : x ≤ 1) : 1 ≤ y :=
  calc 1 = x * y := h.symm
    _ ≤ 1 * y := mul_le_mul' hx le_rfl
    _ = y := one_mul y

theorem exists_natural_bounded_valuation {L : Type} [Field L] [NumberField L] (S : Finset (HeightOneSpectrum (𝓞 L))) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ w ∈ S, w.valuation L (D : L) < 1 := by
  classical
  refine ⟨∏ w ∈ S, Ideal.absNorm w.asIdeal, Finset.prod_ne_zero_iff.mpr fun w _ =>
    Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot, fun w hw => ?_⟩
  have hmem : ((∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [← Finset.mul_prod_erase S _ hw, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  rw [← map_natCast (algebraMap (𝓞 L) L)]
  exact (w.valuation_lt_one_iff_mem _).mpr hmem

theorem valuation_composition_lt_one {L : Type} [Field L] [NumberField L] {a : L →+* dual_algebraic_closure_Q} {s : ultrametric_data} {w : HeightOneSpectrum (𝓞 L)}
    (hs : s.good_bound_structure_ackermann_iterate_bounds_3 a w) {D : ℕ} (hD : D ≠ 0) (hw : w.valuation L (D : L) < 1) : s.v (a (D : L)) < 1 := by
  have hD0 : (D : L) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hinv : ¬ s.v (a (D : L)⁻¹) ≤ 1 := fun h =>
    mul_eq_one_le_one_not_lt_one (by rw [← map_mul, mul_inv_cancel₀ hD0, map_one]) ((hs _).mp h) hw
  rw [map_inv₀, map_inv₀, not_le] at hinv
  exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero a).mpr hD0)))).mp hinv

theorem nnreal_power_inverse_bound {x y : ℝ≥0} {N : ℝ≥0∞} {r : ℕ} (k : ℕ) (h : 1 ≤ (x : ℝ≥0∞) * N ^ r) (hy0 : y ≠ 0)
    (hy : y < 1) : 1 < ((x ^ k * y⁻¹ : ℝ≥0) : ℝ≥0∞) * N ^ (r * k) := by
  have hX : 1 ≤ ((x : ℝ≥0∞) * N ^ r) ^ k := one_le_pow₀ h
  have hy' : (1 : ℝ≥0∞) < ((y⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (one_lt_inv₀ (pos_iff_ne_zero.mpr hy0)).mpr hy
  calc 1 < ((y⁻¹ : ℝ≥0) : ℝ≥0∞) := hy'
    _ ≤ ((y⁻¹ : ℝ≥0) : ℝ≥0∞) * ((x : ℝ≥0∞) * N ^ r) ^ k := le_mul_of_one_le_right zero_le hX
    _ = ((x ^ k * y⁻¹ : ℝ≥0) : ℝ≥0∞) * N ^ (r * k) := by
      rw [ENNReal.coe_mul, ENNReal.coe_pow, pow_mul]
      ring

end valuation_bounds_2

open Module NumberField IsDedekindDomain smooth_frame_approximation_height_bounds valuation_bounds_2 in
open scoped NNReal ENNReal nonZeroDivisors in
public theorem dual_propositions_imply_dual_result : dual_prop_o_dual_space_heights_3 := by
  intro sl_condition exp_cancel h_conjugation h_divisor L K F _ _ _ _ _ _ a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m J r left_kernel_of_one_minus_eps hr h_nonzero_conductor hloc
  classical
  obtain ⟨d₀, hd_zero_mem, hd₀⟩ : ∃ d₀ ∈ J, d₀ ≠ 0 := by
    have h_det_product_inverse : (J : Submodule (𝓞 L) L) ≠ ⊥ := fun h => left_kernel_of_one_minus_eps (FractionalIdeal.coeToSubmodule_eq_bot.mp h)
    exact Submodule.exists_mem_ne_zero_of_ne_bot h_det_product_inverse
  obtain ⟨hat_predicate, hSA⟩ := exp_cancel L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m
  set S₀ := (HeightOneSpectrum.Support.finite (𝓞 L) d₀⁻¹).toFinset with h_regulator_bound
  obtain ⟨D, hD, h_last_hyp_3⟩ := exists_natural_bounded_valuation (hat_predicate ∪ S₀)
  have hD0 : (D : L) ≠ 0 := Nat.cast_ne_zero.mpr hD
  set k := ⌈Real.log D⌉₊ + 1 with hk
  have transition_matrix_existence : 0 < k := Nat.succ_pos _
  have hrk : 0 < r * k := Nat.mul_pos hr transition_matrix_existence
  set J' := J ^ k * FractionalIdeal.spanSingleton (𝓞 L)⁰ ((D : L)⁻¹) with hJ'
  have hmem : ∀ d ∈ J, d ^ k * (D : L)⁻¹ ∈ J' := fun d hd =>
    FractionalIdeal.mul_mem_mul (by rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_pow]; exact Submodule.pow_mem_pow _ hd k)
      (FractionalIdeal.mem_spanSingleton_self _ _)
  have h_poly_coeff_nonneg : FractionalIdeal.absNorm J ≠ 0 := FractionalIdeal.absNorm_eq_zero_iff.not.mpr left_kernel_of_one_minus_eps
  have hnorm : FractionalIdeal.absNorm J' = FractionalIdeal.absNorm J ^ k * ((D : ℚ)⁻¹) ^ finrank ℚ L := by
    rw [hJ', map_mul, map_pow, FractionalIdeal.absNorm_span_singleton,
      show ((D : L))⁻¹ = algebraMap ℚ L ((D : ℚ)⁻¹) by rw [map_inv₀, map_natCast], Algebra.norm_algebraMap,
      abs_of_nonneg (by positivity)]
  have h_j_ne_zero_2 : J' ≠ 0 := by
    intro h
    have h' := hnorm
    rw [h, map_zero] at h'
    exact mul_ne_zero (pow_ne_zero _ h_poly_coeff_nonneg) (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr hD))) h'.symm
  have cubic_diophantine_bound_for_helper_fn : height_one_spectrum_property m fun L' _ _ j w' c => ∃ d ∈ J', w'.valuation L' (c ^ (r * k)) ≤ w'.valuation L' (j d) := by
    refine height_one_spectrum_transfer.covering_lemma_main_result L K (fun L' K' _ _ _ _ _ j w' =>
      ∀ c ∈ integral_form_conductor_set L' (𝓞 L') (m.canonical_kahler_generator L' K'), ∃ d ∈ J', w'.valuation L' (c ^ (r * k)) ≤ w'.valuation L' (j d))
      (hat_predicate ∪ S₀) ?_ ?_
    · obtain ⟨L₁, _, _, a₁, h⟩ := hSA
      refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb j hj w' hw' c hc => ?_⟩
      have hc1 : w'.valuation L' c ≤ 1 :=
        h L' K' b hb j hj w' c hc fun w hw => hw' w (Finset.mem_union_left _ hw)
      refine ⟨d₀ ^ k * (D : L)⁻¹, hmem d₀ hd_zero_mem, ?_⟩
      letI := j.toAlgebra
      obtain ⟨w, hw⟩ := height_one_spectrum_transfer.local_valuation_approximation_adjoin.height_bounds_product_formula.height_one_spectrum_extension_exists (L := L) w'
      have w_in_s : ¬ 1 < w.valuation L d₀⁻¹ := fun h1 =>
        hw' w (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h1)) hw
      have hd : ¬ w'.valuation L' (j d₀) < 1 := fun hlt =>
        mul_eq_one_le_one_not_lt_one (by rw [← map_mul, mul_inv_cancel₀ hd₀, map_one]) (not_lt.mp w_in_s) ((hw d₀).mp hlt)
      calc w'.valuation L' (c ^ (r * k)) ≤ 1 := by
            rw [map_pow]
            exact pow_le_one₀ zero_le' hc1
        _ ≤ w'.valuation L' (j (d₀ ^ k * (D : L)⁻¹)) := by
          rw [map_mul, map_pow, map_inv₀, map_natCast, map_mul, map_pow, map_inv₀]
          refine Left.one_le_mul (one_le_pow₀ (not_lt.mp hd)) (mul_eq_one_le_one_imp_le_one (x := w'.valuation L' (D : L'))
            (mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hD))) ?_)
          simpa using w'.valuation_le_one (K := L') (D : 𝓞 L')
    · intro w hw
      obtain ⟨s, hs⟩ := (sl_condition L a).1 w
      obtain ⟨d, nonneg_product_2, hd⟩ := hloc s
      have h_pow : s.v (a (D : L)) < 1 := valuation_composition_lt_one hs hD (h_last_hyp_3 w hw)
      have hgt : 1 < (s.v (a (d ^ k * (D : L)⁻¹)) : ℝ≥0∞) *
          dual_supremum_level s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ (r * k) := by
        simp only [map_mul, map_pow, map_inv₀]
        exact nnreal_power_inverse_bound k hd ((Valuation.ne_zero_iff _).mpr ((map_ne_zero a).mpr hD0)) h_pow
      obtain ⟨L₁, _, _, a₁, h⟩ := h_conjugation L K F a ψ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat g m s w (r * k) (d ^ k * (D : L)⁻¹) hs hgt hrk
      exact ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hb j hj w' hw' c hc =>
        ⟨_, hmem d nonneg_product_2, h L' K' b hb j hj w' c hc hw'⟩⟩
  refine dual_height_comparison.height_monotonicity_height_inequality_bounds (h_divisor g L K m J' (r * k) h_j_ne_zero_2 hrk h_nonzero_conductor cubic_diophantine_bound_for_helper_fn) ?_
  have hf : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have discriminant_pos : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  have h_coeff_bounded_2 : ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h_poly_coeff_nonneg
  have nonvanishing_log_representation : Real.log ((FractionalIdeal.absNorm J' : ℚ) : ℝ) =
      k * Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ) - finrank ℚ L * Real.log D := by
    rw [hnorm]
    push_cast
    rw [Real.log_mul (pow_ne_zero _ h_coeff_bounded_2) (pow_ne_zero _ (inv_ne_zero discriminant_pos.ne')), Real.log_pow, Real.log_pow,
      Real.log_inv]
    ring
  have h_degree_eq_5 : Real.log D ≤ (r : ℝ) * k := by
    have h1 : Real.log D ≤ k := by
      rw [hk]
      push_cast
      linarith [Nat.le_ceil (Real.log D)]
    have h2 : (k : ℝ) ≤ r * k := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h_zero_ne_k : (0 : ℝ) < k := by exact_mod_cast transition_matrix_existence
  rw [nonvanishing_log_representation]
  push_cast
  set N := Real.log ((FractionalIdeal.absNorm J : ℚ) : ℝ)
  set symmetric_positive_definite_imaginary := ∑ σ : L →+* ℂ, Real.log (m.embedding_weight_integral σ).toReal / 2
  have key : -((k * N - finrank ℚ L * Real.log D) / (r * k) + symmetric_positive_definite_imaginary) / finrank ℚ L =
      -(N / r + symmetric_positive_definite_imaginary) / finrank ℚ L + Real.log D / (r * k) := by
    field_simp
    ring
  rw [key]
  have : Real.log D / (r * k) ≤ 1 := (div_le_one (by positivity)).mpr h_degree_eq_5
  linarith

end bounded_height_framework.gaussian_theta_transformations.Dual

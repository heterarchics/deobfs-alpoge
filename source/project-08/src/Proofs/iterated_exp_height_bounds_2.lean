module
public import Proofs.bounded_coefficient_polynomial
import Proofs.number_field_height_extension

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module PowerSeries Height

private def tower_double_exp_valuation_height_bounds_5 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma pow_two_k_pos (k : ℕ) : 0 < tower_double_exp_valuation_height_bounds_5 k := by
  unfold tower_double_exp_valuation_height_bounds_5
  positivity

private lemma log_pow_two_k (k : ℕ) : log (tower_double_exp_valuation_height_bounds_5 k : ℝ) = 2 ^ k * log 2 := by
  unfold tower_double_exp_valuation_height_bounds_5
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  ring

private lemma log_lower_bound_pow_two {k p : ℕ} (hp : tower_double_exp_valuation_height_bounds_5 k ≤ p) : 2 ^ k * log 2 ≤ log p := by
  have hpos : (0 : ℝ) < (tower_double_exp_valuation_height_bounds_5 k : ℝ) := by exact_mod_cast pow_two_k_pos k
  have hle : (tower_double_exp_valuation_height_bounds_5 k : ℝ) ≤ p := by exact_mod_cast hp
  rw [← log_pow_two_k]
  exact Real.log_le_log hpos hle

private lemma log_p_lower_bound_weaker {p : ℕ} (hp : security_parameter_bound ≤ p) : (10 : ℝ) ^ 45 ≤ log p := by
  have hp' : tower_double_exp_valuation_height_bounds_5 160 ≤ p := hp
  have h1 := log_lower_bound_pow_two hp'
  have h2 : (10 : ℝ) ^ 45 ≤ 2 ^ 160 * log 2 := by
    have := Real.log_two_gt_d9
    nlinarith
  linarith

private lemma height_invariant_under_algebra_map_valuation_height_bounds_5 (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have discrete_gaussian_lattice : (algebraMap F L ∘ ![x, 1]) = ![algebraMap F L x, 1] := by
    funext i
    fin_cases i <;> simp
  have nonvanishing_log_representation : logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
    rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← discrete_gaussian_lattice, bounded_height_framework.ring_localization_derivation.logHeight_extension_linear]
  have hk : (0 : ℝ) < finrank F L := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, nonvanishing_log_representation, ← Module.finrank_mul_finrank ℚ F L]
  push_cast
  field_simp

private lemma j_invariant_formula_diophantine_approximation_and_torsion {F L : Type} [Field F] [Field L] [Algebra F L]
    (W : WeierstrassCurve F) : j_invariant_variant (W.baseChange L) = algebraMap F L (j_invariant_variant W) := by
  rw [j_invariant_variant, j_invariant_variant, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
    map_div₀, map_pow]

private lemma valuation_six_one_implies_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (reduction_coordinate_height_dichotomy : w.valuation L (6 : L) = 1) :
    w.valuation L (1728 : L) = 1 := by
  have h_two_pow_bound : w.valuation L (2 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have h_val_bound_8 : w.valuation L (3 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul]
    norm_num
    exact reduction_coordinate_height_dichotomy
  have h2 : w.valuation L (2 : L) = 1 := by
    refine le_antisymm h_two_pow_bound ?_
    by_contra hlt
    rw [not_le] at hlt
    have : w.valuation L (2 : L) * w.valuation L (3 : L) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h_val_bound_8) hlt
    rw [h23] at this
    exact lt_irrefl _ this
  have : (1728 : L) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, reduction_coordinate_height_dichotomy, h2]
  simp

private lemma valuation_j_times_j_minus_1728_eq_j_minus_j0 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (j : L) (j₀ : ℤ) (reduction_coordinate_height_dichotomy : w.valuation L (6 : L) = 1) (hj0 : j₀ = 0 ∨ j₀ = 1728)
    (h_approx_bound_6 : w.valuation L (j - j₀) < 1) : local_deficiency w (j * (j - 1728)) = local_deficiency w (j - j₀) := by
  have h_1728_ne_zero := valuation_six_one_implies_one w reduction_coordinate_height_dichotomy
  rcases hj0 with rfl | rfl
  · have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : w.valuation L j < 1 := by simpa using h_approx_bound_6
    have hsub : w.valuation L (j - 1728) =    1 := by
      rw [(w.valuation L).map_sub_swap,
        (w.valuation L).map_sub_eq_of_lt_left (by rw [h_1728_ne_zero]; exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat), h_1728_ne_zero]
    simp only [local_deficiency, map_mul, hsub, mul_one, Int.cast_zero, sub_zero]
  · have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : w.valuation L (j - 1728) < 1 := by simpa using h_approx_bound_6
    have hj : w.valuation L j = 1 := by
      have : j = 1728 + (j - 1728) := by ring
      rw [this, (w.valuation L).map_add_eq_of_lt_left  (by rw [h_1728_ne_zero]; exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat), h_1728_ne_zero]
    simp only [local_deficiency, map_mul, hj, one_mul]
    push_cast
    rfl

private lemma valuation_power_inequality_valuation_height_bounds_5 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {z s : L} (M : ℕ) (hz : z ≠ 0)
    (h : w.valuation L z ≤ w.valuation L s ^ M) : (M : ℤ) * local_deficiency w s ≤ local_deficiency w z := by
  have h_val_bound_5 : w.valuation L z ≠ 0 := by simpa using hz
  have hvs : w.valuation L s ^ M ≠ 0 := by
    intro h0
    exact h_val_bound_5 (le_antisymm (h0 ▸ h) zero_le)
  have nonvanishing_log_representation := (WithZero.log_le_log h_val_bound_5 hvs).mpr h
  rw [WithZero.log_pow, nsmul_eq_mul] at nonvanishing_log_representation
  simp only [local_deficiency]
  linarith

private lemma main_log_height_inequality {L : Type} [Field L] [NumberField L] (h_moment_condition : height_sum_inequality_valuation_height_bounds_5)
    (h_eval_eq_7 : valuation_bound_aeval_valuation_height_bounds_5_3) (p M : ℕ) (H : ℝ) (P : MvPolynomial (Fin 2) ℚ) (j j' : L)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), cm_point_condition p j₀ u ∧ modular_equation_condition (j₀ : L) u φ ∧
      w.valuation L (6 : L) = 1 ∧ w.valuation L (j - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (j' - j₀ - (trunc μ φ).eval (j - j₀)) ≤ w.valuation L (j - j₀) ^ μ)
    (hP : bounded_coefficients_valuation_height_bounds_5 H P) (h_homogeneous_in_set : divisibility_condition_valuation_height_bounds_5 p M P)
    (kernel_nonzero : MvPolynomial.aeval ![j, j'] P ≠ 0) :
    (M : ℝ) * ∑ w ∈ S, (local_deficiency w (j * (j - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) ≤
      logHeight₁ (MvPolynomial.aeval ![j, j'] P) := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun w hw => ?_) (h_moment_condition L _ S kernel_nonzero)
  obtain ⟨j₀, u, φ, h_nonzero_conductor, h_intro_b, reduction_coordinate_height_dichotomy, h_approx_bound_6, hint, hcong⟩ := hS w hw
  have hj0 : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, h | h⟩ := h_nonzero_conductor
    · exact Or.inr h.1
    · exact Or.inl h.1
  have log_height_division_bound := h_homogeneous_in_set L j₀ u φ h_nonzero_conductor h_intro_b
  have complex_sign_to_zmod2 := h_eval_eq_7 L w P H M j₀ φ j j' hP log_height_division_bound hint h_approx_bound_6 hcong
  have add_order_eq_n := valuation_power_inequality_valuation_height_bounds_5 w M kernel_nonzero complex_sign_to_zmod2
  rw [valuation_j_times_j_minus_1728_eq_j_minus_j0 w j j₀ reduction_coordinate_height_dichotomy hj0 h_approx_bound_6]
  have hN : 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) := log_natCast_nonneg _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hN
  refine le_trans ?_ (le_max_left _ _)
  exact_mod_cast add_order_eq_n

private lemma bound_inequality_small_coefficient (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l))) / 10 ^ 9 ≤
      h / 5000 + l ^ 3 := by
  have nonvanishing_log_representation : Real.log (99999 + 1) ≤ 99999 + 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have w_iterated_bound : (102 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hll : 102 * l ≤ l * l := by nlinarith
  have h_witness_24 : l * l ≤ l ^ 3 := by nlinarith
  have e1 : 10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l)) ≤
      199998 * h + 100009999900 * l + 200000 := by
    norm_num at nonvanishing_log_representation ⊢
    linarith
  have e2 : (h / 5000 + l ^ 3) * 10 ^ 9 = 200000 * h + 1000000000 * l ^ 3 := by ring
  rw [div_le_iff₀ (by norm_num), e2]
  linarith

private lemma bound_inequality_large_coefficient (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 33 * l + 2 * Real.log (2 * 10 ^ 8 + 1) + 2 * 10 ^ 8 * (h + (h + 100 * l))) /
      (3 * 10 ^ 15) ≤ h / 5000 + l ^ 3 := by
  have nonvanishing_log_representation : Real.log (2 * 10 ^ 8 + 1) ≤ 2 * 10 ^ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 10 ^ 8 + 1 by norm_num)
    linarith
  have h_last_bound : 0 ≤ l := le_trans (by positivity) hl
  have linear_le_tower : (10 : ℝ) ^ 90 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 90 = ((10 : ℝ) ^ 45) ^ 2 := by norm_num
      _ ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  have h_witness_24 : (10 : ℝ) ^ 90 * l ≤ l ^ 3 := by
    have e : l ^ 3 = l ^ 2 * l := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right linear_le_tower h_last_bound
  rw [div_le_iff₀ (by positivity)]
  have e1 : (h / 5000 + l ^ 3) * (3 * 10 ^ 15) = 6 * 10 ^ 11 * h + 3 * 10 ^ 15 * l ^ 3 := by ring
  have e2 : (2 * 10 ^ 8 : ℝ) * (h + (h + 100 * l)) = 4 * 10 ^ 8 * h + 2 * 10 ^ 10 * l := by ring
  rw [e1, e2]
  have h_iterate_product_bound : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  linarith

private lemma log_times_linear_le_cubic (l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) :
    (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l) ≤ l ^ 3 := by
  have h_last_bound : 0 ≤ l := le_trans (by positivity) hl
  have nonvanishing_log_representation : Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) ≤ 10 ^ 33 * l := by
    have h1 := Real.log_le_sub_one_of_pos (x := 4 * (2 * 10 ^ 8 + 1) ^ 2) (by norm_num)
    have h2 : (4 * (2 * 10 ^ 8 + 1) ^ 2 - 1 : ℝ) ≤ 10 ^ 33 * 10 ^ 45 := by norm_num
    have h3 : (10 : ℝ) ^ 33 * 10 ^ 45 ≤ 10 ^ 33 * l := by gcongr
    linarith
  have hll : (10 : ℝ) ^ 90 ≤ l * l := by
    have := mul_le_mul hl hl (by positivity) h_last_bound
    have e : (10 : ℝ) ^ 45 * 10 ^ 45 = 10 ^ 90 := by norm_num
    linarith
  calc (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l)
      ≤ (2 * (2 * 10 ^ 8) : ℝ) * (10 ^ 33 * l + 10 ^ 33 * l) := by gcongr
    _ ≤ 10 ^ 90 * l := by nlinarith
    _ ≤ (l * l) * l := by gcongr
    _ = l ^ 3 := by ring

private lemma valuation_six_of_valuation_prime {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L (6 : L) = 1 := by
  have reduction_coordinate_height_dichotomy : w.valuation L (6 : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (6 : 𝓞 L)
    exact_mod_cast this
  have hp : w.valuation L (p : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (p : 𝓞 L)
    exact_mod_cast this
  rw [map_mul] at h
  refine le_antisymm reduction_coordinate_height_dichotomy ?_
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_one_of_lt_of_le hlt hp
  rw [h] at this
  exact lt_irrefl _ this

@[expose] public section

theorem torsion_point_height_bound_conclusion : main_conclusion_valuation_height_bounds_5_3 := by
  intro h_height_bound_12 hAC h_norm_convergence h_extra_21 theta_transform_prop h_moment_condition hm_applied base_point_image h_intro_45 h_eval_eq_7 hCB h_span_insert main_implication_5 h_poly_identity h_prop_2 morphism_point F L _ _ _ _ _ W p T S ξ
    hΔ hp hpc hξ hT hS
  by_cases h_j_bound_2 : ht (j_invariant_variant W) ≤ log p ^ 3
  · exact Or.inl h_j_bound_2
  right
  have hl := log_p_lower_bound_weaker hpc
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have p_ge_five : 5 ≤ p := by
    by_contra hlt
    have h4 : (p : ℝ) ≤ 4 := by exact_mod_cast (by omega : p ≤ 4)
    have h1 : log (p : ℝ) ≤ log 4 := Real.log_le_log (by linarith) h4
    have h2 : log (4 : ℝ) ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : (4 : ℝ) < 10 ^ 45 := by norm_num
    linarith
  obtain ⟨B, hB0, h_choice_3, hBc, h_special_eigvec⟩ := h_intro_45 hAC hm_applied base_point_image p hp hpc
  obtain ⟨A, normalized_cross_term, h_chart_def, hAv, hAB⟩ := main_implication_5 hAC h_norm_convergence h_extra_21 hm_applied base_point_image hCB h_span_insert p B hp hpc hB0 h_choice_3
  clear hpc
  have ring_equiv_mul_div_identity : 0 ≤ log (p : ℝ) := by linarith [show (0 : ℝ) < 10 ^ 45 by positivity]
  have hpos : 0 ≤ ht (j_invariant_variant W) := by
    have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
    linarith [not_le.mp h_j_bound_2]
  have j_eq_j_prime : j_invariant_variant (W.baseChange L) = algebraMap F L (j_invariant_variant W) := j_invariant_formula_diophantine_approximation_and_torsion W
  have h_aeval_equality : (W.baseChange L).Δ ≠ 0 := by
    change (W.map (algebraMap F L)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have h_intro_74 : ht (algebraMap F L (j_invariant_variant W)) = ht (j_invariant_variant W) := height_invariant_under_algebra_map_valuation_height_bounds_5 F L (j_invariant_variant W)
  have h_ht_bound_2 : ht (modified_c4_invariant (W.baseChange L) p T) ≤ ht (j_invariant_variant W) + 100 * log p := by
    have := h_height_bound_12 L (W.baseChange L) p T h_aeval_equality hp p_ge_five hT
    rwa [j_eq_j_prime, h_intro_74] at this
  have hS' : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), cm_point_condition p j₀ u ∧
      modular_equation_condition (j₀ : L) u φ ∧ w.valuation L (6 : L) = 1 ∧
      w.valuation L (algebraMap F L (j_invariant_variant W) - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (modified_c4_invariant (W.baseChange L) p T - j₀ -
        (trunc μ φ).eval (algebraMap F L (j_invariant_variant W) - j₀)) ≤
          w.valuation L (algebraMap F L (j_invariant_variant W) - j₀) ^ μ := by
    intro w hw
    obtain ⟨j₀, u, φ, hm, ha, hc, hμ⟩ := theta_transform_prop F L W p T w ξ hΔ hp p_ge_five hT hξ (hS w hw)
    rw [j_eq_j_prime] at hc hμ
    exact ⟨j₀, u, φ, hm, ha, valuation_six_of_valuation_prime w p (hS w hw).1, hc, fun μ => (hμ μ).1,
      fun μ => (hμ μ).2⟩
  have hsum : (∑ w ∈ S, (local_deficiency w (algebraMap F L (j_invariant_variant W * (j_invariant_variant W - 1728))) : ℝ) *
      log (Ideal.absNorm w.asIdeal)) = ∑ w ∈ S, (local_deficiency w (algebraMap F L (j_invariant_variant W) *
        (algebraMap F L (j_invariant_variant W) - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) := by
    simp only [map_mul, map_sub, map_ofNat]
  rw [hsum]
  have total_coeff_degree : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have p_j_eq_two_false : ∀ (P : MvPolynomial (Fin 2) ℚ) (M D : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
      (∀ i, P.degreeOf i ≤ D) → bounded_coefficients_valuation_height_bounds_5 H P → divisibility_condition_valuation_height_bounds_5 p M P →
      MvPolynomial.aeval ![algebraMap F L (j_invariant_variant W), modified_c4_invariant (W.baseChange L) p T] P ≠ 0 →
      (∑ w ∈ S, (local_deficiency w (algebraMap F L (j_invariant_variant W) * (algebraMap F L (j_invariant_variant W) - 1728)) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
          (Real.log H + 2 * Real.log (D + 1) +
            D * (ht (j_invariant_variant W) + (ht (j_invariant_variant W) + 100 * log p))) / M := by
    intro P M D H hM hH h_divides hPc h_matrix_identity kernel_nonzero
    have ceiling_quotient_formula := main_log_height_inequality h_moment_condition h_eval_eq_7 p M H P _ _ S hS' hPc h_matrix_identity kernel_nonzero
    have degree_formula_local_embedding_approximation := morphism_point L P D H (algebraMap F L (j_invariant_variant W)) (modified_c4_invariant (W.baseChange L) p T) hH h_divides hPc
    rw [h_intro_74] at degree_formula_local_embedding_approximation
    have unit_shift_lemma : logHeight₁ (MvPolynomial.aeval
        ![algebraMap F L (j_invariant_variant W), modified_c4_invariant (W.baseChange L) p T] P) =
        finrank ℚ L * ht (MvPolynomial.aeval
          ![algebraMap F L (j_invariant_variant W), modified_c4_invariant (W.baseChange L) p T] P) := by
      unfold ht
      field_simp
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hD0 : (0 : ℝ) ≤ D := by positivity
    have pair_four_eq_neg : ht (MvPolynomial.aeval
        ![algebraMap F L (j_invariant_variant W), modified_c4_invariant (W.baseChange L) p T] P) ≤
        Real.log H + 2 * Real.log (D + 1) + D * (ht (j_invariant_variant W) + (ht (j_invariant_variant W) + 100 * log p)) :=
      degree_formula_local_embedding_approximation.trans (by nlinarith [h_ht_bound_2])
    rw [div_le_div_iff₀ total_coeff_degree hMr]
    nlinarith [mul_le_mul_of_nonneg_left pair_four_eq_neg total_coeff_degree.le]
  have h_l1_norm_height : ∀ i, B.degreeOf i ≤ 99999 := fun i => by have := h_choice_3 i; omega
  have one_le_h : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 11 := one_le_pow₀ hp1
  have h_coeff_vanishes_3 : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 33 := one_le_pow₀ hp1
  by_cases h_fiber_eq : MvPolynomial.aeval ![algebraMap F L (j_invariant_variant W), modified_c4_invariant (W.baseChange L) p T] B = 0
  · by_cases h_det_eq : MvPolynomial.aeval
        ![algebraMap F L (j_invariant_variant W), modified_c4_invariant (W.baseChange L) p T] A = 0
    · exfalso
      have h_weighted_sum_bound_4 : bounded_coefficients_valuation_height_bounds_5 ((p : ℝ) ^ 10 ^ 33) B := fun m => by
        obtain ⟨z, hz, hzb⟩ := hBc m
        exact ⟨z, hz, hzb.trans (pow_le_pow_right₀ hp1 (by norm_num))⟩
      obtain ⟨f, rational_in_zmultiples_implies_zero, bilinear_form_sub_left, hfz⟩ := h_prop_2 A B (2 * 10 ^ 8) ((p : ℝ) ^ 10 ^ 33) h_coeff_vanishes_3 hAB normalized_cross_term
        (fun i => (h_l1_norm_height i).trans (by norm_num)) h_chart_def h_weighted_sum_bound_4
      have h_filter_cond := hfz L _ _ h_det_eq h_fiber_eq
      have in_tsch_eval : Polynomial.aeval (j_invariant_variant W) f = 0 := by
        apply (algebraMap F L).injective
        rw [← Polynomial.aeval_algebraMap_apply, map_zero]
        exact h_filter_cond
      have bounded_integral_power_and_root := h_poly_identity F f (j_invariant_variant W) rational_in_zmultiples_implies_zero in_tsch_eval
      obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr rational_in_zmultiples_implies_zero
      have h_sqrt_pos_2 : 0 < ∑ i ∈ f.support, |(f.coeff i : ℝ)| := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => abs_nonneg _) hi)
        exact abs_pos.mpr (by exact_mod_cast Polynomial.mem_support_iff.mp hi)
      have nonvanishing_log_representation := Real.log_le_log h_sqrt_pos_2 bilinear_form_sub_left
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at nonvanishing_log_representation
      push_cast at nonvanishing_log_representation
      have := log_times_linear_le_cubic (log p) hl
      norm_num at this nonvanishing_log_representation
      linarith [not_le.mp h_j_bound_2]
    · refine (p_j_eq_two_false A (3 * 10 ^ 15) (2 * 10 ^ 8) _ (by norm_num) h_coeff_vanishes_3 normalized_cross_term h_chart_def hAv h_det_eq).trans ?_
      rw [Real.log_pow]
      push_cast
      have := bound_inequality_large_coefficient (ht (j_invariant_variant W)) (log p) hl hpos
      linarith
  · refine (p_j_eq_two_false B (10 ^ 9) 99999 _ (by norm_num) one_le_h h_l1_norm_height hBc h_special_eigvec h_fiber_eq).trans ?_
    rw [Real.log_pow]
    push_cast
    have := bound_inequality_small_coefficient (ht (j_invariant_variant W)) (log p) hl hpos
    linarith

end

end valuation_height_bounds_4

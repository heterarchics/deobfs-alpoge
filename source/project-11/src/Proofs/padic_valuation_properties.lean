import Proofs.schanuel_height_determinant

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open Polynomial NumberField IsDedekindDomain witt_vector_height_assembly.hensel_lift_transcendence

namespace valuation_properties_2

section l_function_analytic
variable {L : Type} [Field L] [NumberField L]

theorem valuation_mul_valuation_padic_decomposition (w : HeightOneSpectrum (𝓞 L)) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    number_field_height_closure.height_one_valuation_log w (y * z) = number_field_height_closure.height_one_valuation_log w y + number_field_height_closure.height_one_valuation_log w z := by
  unfold number_field_height_closure.height_one_valuation_log
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

theorem valuation_log_of_natural_positive {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : number_field_height_closure.prime_in_valuation_ideal w q) :
    0 < number_field_height_closure.height_one_valuation_log w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have kernel_nonzero : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have h := (WithZero.log_lt_log kernel_nonzero one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold number_field_height_closure.height_one_valuation_log
  omega

theorem valuation_of_q_times_y {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : number_field_height_closure.prime_in_valuation_ideal w q) {y : L}
    (hy : y ≠ 0) :
    number_field_height_closure.valuation_ratio w q ((q : L) * y) = 1 + number_field_height_closure.valuation_ratio w q y := by
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have h : (0 : ℝ) < number_field_height_closure.height_one_valuation_log w (q : L) := by exact_mod_cast valuation_log_of_natural_positive hq
  unfold number_field_height_closure.valuation_ratio
  rw [valuation_mul_valuation_padic_decomposition w zero_character_bounded_denominator hy]
  push_cast
  field_simp

theorem valuation_unit_gives_zero_normalized {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    number_field_height_closure.valuation_ratio w q y = 0 := by
  simp [number_field_height_closure.valuation_ratio, number_field_height_closure.height_one_valuation_log, h]

theorem valuation_y_and_one_minus_y_unit {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h₀ : w.valuation L y = 1)
    (h₁ : w.valuation L (1 - y) = 1) : number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio w q) y = 0 :=
        by
  simp [number_field_height_closure.truncated_valuation_sum, valuation_unit_gives_zero_normalized q h₀, valuation_unit_gives_zero_normalized q h₁]

theorem valuation_preserved_under_embedding_valuation_properties_2 {F : Type} [Field F] [NumberField F] (ψ : F →ₐ[ℚ] L)
    (P : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F}
    (hy : P.valuation F y = 1) : w.valuation L (ψ y) = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h₁ : 1 ≤ w.valuation L (ψ y) := not_lt.1 fun h => (hP y).2 h |>.ne hy
  have h₂ : 1 ≤ w.valuation L (ψ y⁻¹) :=
      not_lt.1 fun h => (hP y⁻¹).2 h |>.ne (by rw [map_inv₀, hy, inv_one])
  have h₃ : w.valuation L (ψ y) * w.valuation L (ψ y⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one, map_one]
  exact le_antisymm (h₃ ▸ le_mul_of_one_le_right' h₂) h₁

end l_function_analytic

theorem valuation_nonneg_valuation_properties_2 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) :
    0 ≤ local_correction_factor P q x₀ := by
  unfold local_correction_factor
  split_ifs
  · have h : (1 : ℝ) / (number_field_height_closure.height_one_valuation_log P (q : F) : ℝ) ≤ 1 := by
      rcases le_or_gt (number_field_height_closure.height_one_valuation_log P (q : F)) 0 with h | h
      · exact (div_nonpos_of_nonneg_of_nonpos zero_le_one (by exact_mod_cast h)).trans zero_le_one
      · rw [div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    linarith
  · exact zero_le_one

section Padic
variable {q : ℕ} [Fact q.Prime]

theorem padic_norm_le_one_of_nonneg_val_valuation_properties_2 {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero h]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
        (neg_nonpos.2 ht)

theorem padic_norm_q_times_t_lt_one {t : ℚ} (ht : 0 ≤ padicValRat q t) :
    padicNorm q (q * t) < 1 := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  have h₁ := padic_norm_le_one_of_nonneg_val_valuation_properties_2 (q := q) ht
  have h₂ : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  exact (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg q)) h₁).trans_lt h₂

end Padic

theorem evaluation_linear_combination_valuation_properties_2 {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) : mv_polynomial_log_derivative t (fun l => ∑ b, c b * v b l) f = ∑ b,
        c b * mv_polynomial_log_derivative t (v b) f := by
  unfold mv_polynomial_log_derivative
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem eval_scalar_mul_valuation_reduction_properties_2 {d : ℕ} (t u : Fin d → ℚ) (r : ℚ) (f : MvPolynomial (Fin d) ℚ) :
    mv_polynomial_log_derivative t (r • u) f = r * mv_polynomial_log_derivative t u f := by
  unfold mv_polynomial_log_derivative
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem matrix_evaluation_ratio {d s : ℕ} {ι : Type} (t : Fin d → ℚ) (C' : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ)
    (f : MvPolynomial (Fin d) ℚ) (l : ι)
    (hl : ∀ b, V b l / x l = mv_polynomial_log_derivative t (v b) f) (a : Fin s) :
    mv_polynomial_log_derivative t ((C' * v) a) f = (C' * V) a l / x l := by
  have h : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  rw [h, evaluation_linear_combination_valuation_properties_2]
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc, hl]

end valuation_properties_2

open valuation_properties_2 in
theorem namespace_bundle_proof : valuation_properties_2 := by
  intro factorization_eq sl_condition m_le_m_sq h_weighted_homog_sum closed_under_d F L ι _ _ _ _ d s e x₀ v x V ψ P w q C hG hw h_q_in_omega_set hP det_bound_divisibility hC hrows
  obtain ⟨hd, hx0, hx1, -, h_intro_b, hsym⟩ := hG
  rcases s with _ | n
  · simp [number_field_height_closure.valuation_ratio, number_field_height_closure.height_one_valuation_log]
  have : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨C', a₀, nonvanishing_transfer, ⟨c, hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩, hint⟩ := factorization_eq ι n q x V C hw.1 hrows
  have det_blocks_11 : (evaluation_matrix_schanuel_height_assembly x₀ ψ (C * v)).det = (evaluation_matrix_schanuel_height_assembly x₀ ψ (C' * v)).det := by
    rw [m_le_m_sq, m_le_m_sq, nonvanishing_transfer]
  have valuation_bound_submodule_2 : (evaluation_matrix_schanuel_height_assembly x₀ ψ (C' * v)).det ≠ 0 := by
    rw [m_le_m_sq, nonvanishing_transfer]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) det_bound_divisibility
  have hsum : ∑ a, ∑ a', (if a = a₀ then local_correction_factor (P a') q x₀ else 0) = ∑ a',
      local_correction_factor (P a') q x₀ := by
    rw [Finset.sum_comm]
    simp
  rw [det_blocks_11, Finset.sum_sub_distrib, ← hsum]
  refine closed_under_d L w q (n + 1) _
      (fun a' => number_field_height_closure.truncated_valuation_sum (number_field_height_closure.valuation_ratio w q) (ψ a' x₀))
    (fun a a' => if a = a₀ then local_correction_factor (P a') q x₀ else 0) hw
    (fun a a' => by split_ifs; exacts [valuation_nonneg_valuation_properties_2 _ _ _, le_rfl]) ?_ valuation_bound_submodule_2
  intro a a' kernel_nonzero
  simp only [evaluation_matrix_schanuel_height_assembly, Matrix.of_apply] at kernel_nonzero ⊢
  have eventually_near_zero_2 : hensel_lift_transcendence.ratio_mod_p x₀ ((C' * v) a) ≠ 0 := fun h => kernel_nonzero (by rw [h, map_zero])
  have height_bound_bilinear : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  split_ifs with ha
  ·
    rw [← ha] at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    have coeff_zero_case : hensel_lift_transcendence.ratio_mod_p x₀ (0 : Fin d → ℚ) = 0 := by simpa using sl_condition F d x₀ 1 0 0
    have group_action_jet_smoothness : hensel_lift_transcendence.ratio_mod_p x₀ ((q : ℚ) • (C' * v) a) = (q : F) * hensel_lift_transcendence.ratio_mod_p x₀ ((C' * v) a) := by
      simpa [coeff_zero_case] using sl_condition F d x₀ q ((C' * v) a) 0
    have hψ : ψ a' (hensel_lift_transcendence.ratio_mod_p x₀ ((q : ℚ) • (C' * v) a)) = (q : L) * ψ a' (hensel_lift_transcendence.ratio_mod_p x₀ ((C' *
        v) a)) := by
      rw [group_action_jet_smoothness, map_mul, map_natCast]
    have h_coeff_ne_zero_2 : hensel_lift_transcendence.ratio_mod_p x₀ ((q : ℚ) • (C' * v) a) ≠ 0 := by
      rw [group_action_jet_smoothness]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hw.1.ne_zero) eventually_near_zero_2
    have prime_spec_base_iff : number_field_height_closure.valuation_ratio w q (ψ a' (hensel_lift_transcendence.ratio_mod_p x₀ ((q : ℚ) • (C' * v) a))) =
        1 + number_field_height_closure.valuation_ratio w q (ψ a' (hensel_lift_transcendence.ratio_mod_p x₀ ((C' * v) a))) := by
      rw [hψ, valuation_of_q_times_y hw kernel_nonzero]
    obtain ⟨γ, hγ⟩ := h_intro_b ((q : ℚ) • C' a)
    have hu : (fun l => ∑ b, ((q : ℚ) • C' a) b * v b l) = (q : ℚ) • (C' * v) a := by
      funext l
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [hu] at hγ
    have hcong : ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f ≠ 0 →
        padicNorm q (mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) ((q : ℚ) • (C' * v) a) f -
          (q * c) * padicValRat q (MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f)) < 1 := by
      intro f hf h0
      obtain ⟨l, hxl, hl⟩ := hsym f hf h0
      have hfac : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
      have boolean_component_weight : padicValRat q (x l) = padicValRat q (MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀)
          f) := by
        rw [hxl, padicValRat.mul (pow_ne_zero _ hfac) h0, padicValRat.pow, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd ((Nat.Prime.dvd_factorial hw.1).not.2 (by omega))]
        simp
      rw [eval_scalar_mul_valuation_reduction_properties_2, matrix_evaluation_ratio _ C' v x V f l hl, ← boolean_component_weight]
      have h : (q : ℚ) * ((C' * V) a l / x l) - q * c * padicValRat q (x l) =
          q * ((C' * V) a l / x l - c * padicValRat q (x l)) := by ring
      rw [h]
      exact padic_norm_q_times_t_lt_one (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat l)
    have hint' : ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        padicNorm q (mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) ((q : ℚ) • (C' * v) a) f) ≤ 1 := by
      intro f hf
      by_cases h0 : MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f = 0
      · simp [mv_polynomial_log_derivative, h0]
      have hρ : padicNorm q ((q : ℚ) * c * padicValRat q
          (MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f)) ≤ 1 := by
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans
            (padic_norm_le_one_of_nonneg_val_valuation_properties_2 hc)
      calc padicNorm q (mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) ((q : ℚ) • (C' * v) a) f)
          = padicNorm q ((mv_polynomial_log_derivative (number_field_height_closure.charpoly_coefficient_map d x₀) ((q : ℚ) • (C' * v) a) f -
              (q * c) * padicValRat q (MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f)) +
              (q * c) * padicValRat q (MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f)) := by
                rw [sub_add_cancel]
        _ ≤ _ := padicNorm.nonarchimedean
        _ ≤ 1 := max_le (hcong f hf h0).le hρ
    have scaled_eval_bound := h_weighted_homog_sum F L (ψ a') w q d x₀ ((q : ℚ) • (C' * v) a) γ hd hw hx0 hx1 hγ h_coeff_ne_zero_2 hint'
    unfold local_correction_factor
    split_ifs with hunit
    · have hw0 := valuation_preserved_under_embedding_valuation_properties_2 (ψ a') (P a') w (hP a') hunit.1
      have hw1 : w.valuation L (1 - ψ a' x₀) = 1 := by
        rw [Valuation.map_sub_swap, ← map_one (ψ a'), ← map_sub]
        exact valuation_preserved_under_embedding_valuation_properties_2 (ψ a') (P a') w (hP a') hunit.2
      rw [valuation_y_and_one_minus_y_unit q hw0 hw1]
      have h := scaled_eval_bound.2.2 h_q_in_omega_set ((q : ℚ) * c) (padic_norm_le_one_of_nonneg_val_valuation_properties_2 hc) hcong hw0 (P a') (hP a')
      rw [prime_spec_base_iff] at h
      linarith
    · have h := scaled_eval_bound.2.1 h_q_in_omega_set
      rw [prime_spec_base_iff] at h
      linarith
  ·
    obtain ⟨γ, hγ⟩ := h_intro_b (C' a)
    rw [← height_bound_bilinear] at hγ
    rw [sub_zero]
    refine (h_weighted_homog_sum F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ eventually_near_zero_2 ?_).2.1 h_q_in_omega_set
    intro f hf
    by_cases h0 : MvPolynomial.eval (number_field_height_closure.charpoly_coefficient_map d x₀) f = 0
    · simp [mv_polynomial_log_derivative, h0]
    obtain ⟨l, -, hl⟩ := hsym f hf h0
    rw [matrix_evaluation_ratio _ C' v x V f l hl]
    exact padic_norm_le_one_of_nonneg_val_valuation_properties_2 (hint a ha l)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly

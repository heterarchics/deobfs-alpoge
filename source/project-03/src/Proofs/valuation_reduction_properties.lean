module
public import Proofs.nonarchimedean_height_det

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open Polynomial NumberField IsDedekindDomain bounded_height_framework.One bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

namespace valuation_properties_3

section l_function_analytic
variable {L : Type} [Field L] [NumberField L]

theorem valuation_mul_brunn_minkowski_lattice (w : HeightOneSpectrum (𝓞 L)) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    valuation_log_val w (y * z) = valuation_log_val w y + valuation_log_val w z := by
  unfold valuation_log_val
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

theorem valuation_of_prime_positive {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : Over w q) : 0 < valuation_log_val w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have kernel_nonzero : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have h := (WithZero.log_lt_log kernel_nonzero one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold valuation_log_val
  omega

theorem valuation_shift_by_prime {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    normalized_valuation_ratio_core_diophantine_approximation w q ((q : L) * y) = 1 + normalized_valuation_ratio_core_diophantine_approximation w q y := by
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have h : (0 : ℝ) < valuation_log_val w (q : L) := by exact_mod_cast valuation_of_prime_positive hq
  unfold normalized_valuation_ratio_core_diophantine_approximation
  rw [valuation_mul_brunn_minkowski_lattice w zero_character_bounded_denominator hy]
  push_cast
  field_simp

theorem valuation_unit_is_zero {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h : w.valuation L y = 1) : normalized_valuation_ratio_core_diophantine_approximation w q y = 0 := by
  simp [normalized_valuation_ratio_core_diophantine_approximation, valuation_log_val, h]

theorem valuation_one_minus_unit_zero {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h₀ : w.valuation L y = 1)
    (h₁ : w.valuation L (1 - y) = 1) : truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) y = 0 := by
  simp [truncated_valuation_sum, valuation_unit_is_zero q h₀, valuation_unit_is_zero q h₁]

theorem valuation_preserved_under_embedding_valuation_reduction_properties_2 {F : Type} [Field F] [NumberField F] (ψ : F →ₐ[ℚ] L) (P : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F}
    (hy : P.valuation F y = 1) : w.valuation L (ψ y) = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h₁ : 1 ≤ w.valuation L (ψ y) := not_lt.1 fun h => (hP y).2 h |>.ne hy
  have h₂ : 1 ≤ w.valuation L (ψ y⁻¹) := not_lt.1 fun h => (hP y⁻¹).2 h |>.ne (by rw [map_inv₀, hy, inv_one])
  have h₃ : w.valuation L (ψ y) * w.valuation L (ψ y⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one, map_one]
  exact le_antisymm (h₃ ▸ le_mul_of_one_le_right' h₂) h₁

end l_function_analytic

theorem nonneg_valuation_reduction_properties_2 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ) (x₀ : F) :
    0 ≤ height_one_spectrum_local_factor P q x₀ := by
  unfold height_one_spectrum_local_factor
  split_ifs
  · have h : (1 : ℝ) / (valuation_log_val P (q : F) : ℝ) ≤ 1 := by
      rcases le_or_gt (valuation_log_val P (q : F)) 0 with h | h
      · exact (div_nonpos_of_nonneg_of_nonpos zero_le_one (by exact_mod_cast h)).trans zero_le_one
      · rw [div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    linarith
  · exact zero_le_one

section Padic
variable {q : ℕ} [Fact q.Prime]

theorem padic_norm_le_one_nonneg_val_padic_norm_log_bounds {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero h]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le) (neg_nonpos.2 ht)

theorem padic_norm_q_times_lt_one {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q (q * t) < 1 := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  have h₁ := padic_norm_le_one_nonneg_val_padic_norm_log_bounds (q := q) ht
  have h₂ : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  exact (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg q)) h₁).trans_lt h₂

end Padic

theorem S_function_linearity {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) : mv_polynomial_log_derivative t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * mv_polynomial_log_derivative t (v b) f := by
  unfold mv_polynomial_log_derivative
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem partial_derivative_log_ratio_smul_homogeneous {d : ℕ} (t u : Fin d → ℚ) (r : ℚ) (f : MvPolynomial (Fin d) ℚ) :
    mv_polynomial_log_derivative t (r • u) f = r * mv_polynomial_log_derivative t u f := by
  unfold mv_polynomial_log_derivative
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem evaluate_linear_combination_via_matrix_product {d s : ℕ} {ι : Type} (t : Fin d → ℚ) (C' : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (f : MvPolynomial (Fin d) ℚ) (l : ι)
    (hl : ∀ b, V b l / x l = mv_polynomial_log_derivative t (v b) f) (a : Fin s) :
    mv_polynomial_log_derivative t ((C' * v) a) f = (C' * V) a l / x l := by
  have h : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  rw [h, S_function_linearity]
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc, hl]

end valuation_properties_3

open valuation_properties_3 in
theorem main_theorem_chain_2_consequence : valuation_properties_3 := by
  intro factorization_eq sl_condition m_le_m_sq h_weighted_homog_sum closed_under_d F L ι _ _ _ _ d s e x₀ v x V ψ P w q C hG hw h_q_in_omega_set hP det_bound_divisibility hC hrows
  obtain ⟨hd, hx0, hx1, -, h_intro_b, hsym⟩ := hG
  rcases s with _ | n
  · simp [normalized_valuation_ratio_core_diophantine_approximation, valuation_log_val]
  have : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨C', a₀, nonvanishing_transfer_2, ⟨c, hc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩, hint⟩ := factorization_eq ι n q x V C hw.1 hrows
  have det_blocks_11 : (conjugate_matrix_def x₀ ψ (C * v)).det = (conjugate_matrix_def x₀ ψ (C' * v)).det := by
    rw [m_le_m_sq, m_le_m_sq, nonvanishing_transfer_2]
  have valuation_bound_submodule_2 : (conjugate_matrix_def x₀ ψ (C' * v)).det ≠ 0 := by
    rw [m_le_m_sq, nonvanishing_transfer_2]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) det_bound_divisibility
  have hsum : ∑ a, ∑ a', (if a = a₀ then height_one_spectrum_local_factor (P a') q x₀ else 0) = ∑ a', height_one_spectrum_local_factor (P a') q x₀ := by
    rw [Finset.sum_comm]
    simp
  rw [det_blocks_11, Finset.sum_sub_distrib, ← hsum]
  refine closed_under_d L w q (n + 1) _ (fun a' => truncated_valuation_sum (normalized_valuation_ratio_core_diophantine_approximation w q) (ψ a' x₀))
    (fun a a' => if a = a₀ then height_one_spectrum_local_factor (P a') q x₀ else 0) hw
    (fun a a' => by split_ifs; exacts [nonneg_valuation_reduction_properties_2 _ _ _, le_rfl]) ?_ valuation_bound_submodule_2
  intro a a' kernel_nonzero
  simp only [conjugate_matrix_def, Matrix.of_apply] at kernel_nonzero ⊢
  have eventually_near_zero_2 : ratio_mod_p x₀ ((C' * v) a) ≠ 0 := fun h => kernel_nonzero (by rw [h, map_zero])
  have height_bound_bilinear : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  split_ifs with ha
  ·
    rw [← ha] at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    have coeff_zero_case : ratio_mod_p x₀ (0 : Fin d → ℚ) = 0 := by simpa using sl_condition F d x₀ 1 0 0
    have group_action_jet_smoothness : ratio_mod_p x₀ ((q : ℚ) • (C' * v) a) = (q : F) * ratio_mod_p x₀ ((C' * v) a) := by
      simpa [coeff_zero_case] using sl_condition F d x₀ q ((C' * v) a) 0
    have hψ : ψ a' (ratio_mod_p x₀ ((q : ℚ) • (C' * v) a)) = (q : L) * ψ a' (ratio_mod_p x₀ ((C' * v) a)) := by
      rw [group_action_jet_smoothness, map_mul, map_natCast]
    have h_coeff_ne_zero_4 : ratio_mod_p x₀ ((q : ℚ) • (C' * v) a) ≠ 0 := by
      rw [group_action_jet_smoothness]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hw.1.ne_zero) eventually_near_zero_2
    have prime_spec_base_iff : normalized_valuation_ratio_core_diophantine_approximation w q (ψ a' (ratio_mod_p x₀ ((q : ℚ) • (C' * v) a))) = 1 + normalized_valuation_ratio_core_diophantine_approximation w q (ψ a' (ratio_mod_p x₀ ((C' * v) a))) := by
      rw [hψ, valuation_shift_by_prime hw kernel_nonzero]
    obtain ⟨γ, hγ⟩ := h_intro_b ((q : ℚ) • C' a)
    have hu : (fun l => ∑ b, ((q : ℚ) • C' a) b * v b l) = (q : ℚ) • (C' * v) a := by
      funext l
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [hu] at hγ
    have hcong : ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (charpoly_coefficient_map d x₀) f ≠ 0 →
        padicNorm q (mv_polynomial_log_derivative (charpoly_coefficient_map d x₀) ((q : ℚ) • (C' * v) a) f -
          (q * c) * padicValRat q (MvPolynomial.eval (charpoly_coefficient_map d x₀) f)) < 1 := by
      intro f hf h0
      obtain ⟨l, hxl, hl⟩ := hsym f hf h0
      have hfac : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
      have boolean_component_weight : padicValRat q (x l) = padicValRat q (MvPolynomial.eval (charpoly_coefficient_map d x₀) f) := by
        rw [hxl, padicValRat.mul (pow_ne_zero _ hfac) h0, padicValRat.pow, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd ((Nat.Prime.dvd_factorial hw.1).not.2 (by omega))]
        simp
      rw [partial_derivative_log_ratio_smul_homogeneous, evaluate_linear_combination_via_matrix_product _ C' v x V f l hl, ← boolean_component_weight]
      have h : (q : ℚ) * ((C' * V) a l / x l) - q * c * padicValRat q (x l) =
          q * ((C' * V) a l / x l - c * padicValRat q (x l)) := by ring
      rw [h]
      exact padic_norm_q_times_lt_one (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat l)
    have hint' : ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        padicNorm q (mv_polynomial_log_derivative (charpoly_coefficient_map d x₀) ((q : ℚ) • (C' * v) a) f) ≤ 1 := by
      intro f hf
      by_cases h0 : MvPolynomial.eval (charpoly_coefficient_map d x₀) f = 0
      · simp [mv_polynomial_log_derivative, h0]
      have hρ : padicNorm q ((q : ℚ) * c * padicValRat q (MvPolynomial.eval (charpoly_coefficient_map d x₀) f)) ≤ 1 := by
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans (padic_norm_le_one_nonneg_val_padic_norm_log_bounds hc)
      calc padicNorm q (mv_polynomial_log_derivative (charpoly_coefficient_map d x₀) ((q : ℚ) • (C' * v) a) f)
          = padicNorm q ((mv_polynomial_log_derivative (charpoly_coefficient_map d x₀) ((q : ℚ) • (C' * v) a) f -
              (q * c) * padicValRat q (MvPolynomial.eval (charpoly_coefficient_map d x₀) f)) +
              (q * c) * padicValRat q (MvPolynomial.eval (charpoly_coefficient_map d x₀) f)) := by rw [sub_add_cancel]
        _ ≤ _ := padicNorm.nonarchimedean
        _ ≤ 1 := max_le (hcong f hf h0).le hρ
    have scaled_eval_bound := h_weighted_homog_sum F L (ψ a') w q d x₀ ((q : ℚ) • (C' * v) a) γ hd hw hx0 hx1 hγ h_coeff_ne_zero_4 hint'
    unfold height_one_spectrum_local_factor
    split_ifs with hunit
    · have hw0 := valuation_preserved_under_embedding_valuation_reduction_properties_2 (ψ a') (P a') w (hP a') hunit.1
      have hw1 : w.valuation L (1 - ψ a' x₀) = 1 := by
        rw [Valuation.map_sub_swap, ← map_one (ψ a'), ← map_sub]
        exact valuation_preserved_under_embedding_valuation_reduction_properties_2 (ψ a') (P a') w (hP a') hunit.2
      rw [valuation_one_minus_unit_zero q hw0 hw1]
      have h := scaled_eval_bound.2.2 h_q_in_omega_set ((q : ℚ) * c) (padic_norm_le_one_nonneg_val_padic_norm_log_bounds hc) hcong hw0 (P a') (hP a')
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
    by_cases h0 : MvPolynomial.eval (charpoly_coefficient_map d x₀) f = 0
    · simp [mv_polynomial_log_derivative, h0]
    obtain ⟨l, -, hl⟩ := hsym f hf h0
    rw [evaluate_linear_combination_via_matrix_product _ C' v x V f l hl]
    exact padic_norm_le_one_nonneg_val_padic_norm_log_bounds (hint a ha l)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

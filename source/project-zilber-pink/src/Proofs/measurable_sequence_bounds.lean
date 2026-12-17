module
public import Proofs.field_sieve_approximation_2
public import Proofs.measurable_sequence_bounds_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.measurable_sequence_inequalities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

private lemma partial_product_bound {S g : ℝ} {om : ℕ → ℝ} (hg : g ≤ 1) (hom : ∀ i, om i ≤ S - 1) (i : ℕ) :
    iterate_step_gap_bounds.fin_pred g om i ≤ S := by
  unfold iterate_step_gap_bounds.fin_pred
  split_ifs with h
  · have := hom 0
    have : max g 0 ≤ 1 := max_le hg zero_le_one
    linarith
  · have := hom (i - 1)
    linarith

private lemma measurable_transformed_sequence {γ : ℝ → ℝ} {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (h_card_sum_2 : Measurable γ)
    (hom : ∀ m, Measurable (om m)) (i : ℕ) : Measurable (scaled_error_bound_gamma γ e om i) := by
  unfold scaled_error_bound_gamma iterate_step_gap_bounds.scaled_error_bound_gamma iterate_step_gap_bounds.fin_pred
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  split_ifs with h
  · exact ((((((hc 0).add (h_card_sum_2.max measurable_const)).add (hc i)).div_const 2).sub_const e).max
      measurable_const).real_toNNReal
  · exact (((((hc (i - 1)).add (hc i)).div_const 2).sub_const e).max measurable_const).real_toNNReal

private lemma measurable_alternative_sequence {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (hom : ∀ m, Measurable (om m)) (i : ℕ) :
    Measurable (error_bound_no_gamma e om i) := by
  unfold error_bound_no_gamma iterate_step_gap_bounds.error_bound_no_gamma
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  exact (((((hc i).add (hc (i + 1))).div_const 2).sub_const e).max measurable_const).real_toNNReal

theorem transform_preservation {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S : ℝ}
    {n : ℕ} {V : Fin 2 → saturation_set → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h_card_sum_2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e) (hi₀ : i₀ + 1 ≤ n)
    (hom : decreasing_truncated_sequence_prop i₀ om) (om_le_s_minus_one : ∀ i μ, (om i μ : ℝ) ≤ S - 1) (ht : w.chain_and_tails_property ω S n (fun _ => ![om, om]) V) :
    w.chain_and_tails_property ω S n (fun _ => ![scaled_error_bound_gamma γ e om, error_bound_no_gamma e om]) V := by
  obtain ⟨hmeas, -, hanti, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := hom
  have hS1 : 1 ≤ S := by have := om_le_s_minus_one 0 0; have := (om 0 0).2; linarith
  have h_max_bound_3 : ∀ i μ, (scaled_error_bound_gamma γ e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold scaled_error_bound_gamma iterate_step_gap_bounds.scaled_error_bound_gamma
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := partial_product_bound (om := fun j => (om j μ : ℝ)) (hγ μ) (fun j => om_le_s_minus_one j μ) i
    have h2 := om_le_s_minus_one i μ
    linarith
  have h_card_sum_bound_2 : ∀ i μ, (error_bound_no_gamma e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold error_bound_no_gamma iterate_step_gap_bounds.error_bound_no_gamma
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := om_le_s_minus_one i μ
    have h2 := om_le_s_minus_one (i + 1) μ
    linarith
  have hX : decreasing_truncated_sequence_prop n (scaled_error_bound_gamma γ e om) := by
    refine ⟨measurable_transformed_sequence h_card_sum_2 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact h_max_bound_3 m μ
    · unfold scaled_error_bound_gamma iterate_step_gap_bounds.scaled_error_bound_gamma
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have hp : iterate_step_gap_bounds.fin_pred (γ μ) (fun j => (om j μ : ℝ)) (m + 1) = om m μ := by
        simp [iterate_step_gap_bounds.fin_pred]
      rw [hp]
      have h1 : (om (m + 1) μ : ℝ) ≤ iterate_step_gap_bounds.fin_pred (γ μ) (fun j => (om j μ : ℝ)) m := by
        unfold iterate_step_gap_bounds.fin_pred
        split_ifs with h0
        · subst h0
          have := hanti 0 μ
          have : (0 : ℝ) ≤ max (γ μ) 0 := le_max_right _ _
          push_cast at *
          linarith [(NNReal.coe_le_coe.mpr (hanti 0 μ))]
        · have h3 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          have a1 := NNReal.coe_le_coe.mpr (hanti m μ)
          have a2 := NNReal.coe_le_coe.mpr (hanti (m - 1) μ)
          rw [h3] at a2
          simp only at *
          linarith
      linarith
    · funext μ
      have hm0 : m ≠ 0 := by omega
      have integer_matrix_one := house_zero_eq_zero_house_function_and_theta_polynomials m (by omega)
      have total_scale := house_zero_eq_zero_house_function_and_theta_polynomials (m - 1) (by omega)
      simp [scaled_error_bound_gamma, iterate_step_gap_bounds.scaled_error_bound_gamma, iterate_step_gap_bounds.fin_pred, hm0, integer_matrix_one, total_scale, he₀]
  have hY : decreasing_truncated_sequence_prop n (error_bound_no_gamma e om) := by
    refine ⟨measurable_alternative_sequence hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact h_card_sum_bound_2 m μ
    · unfold error_bound_no_gamma iterate_step_gap_bounds.error_bound_no_gamma
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have a1 := NNReal.coe_le_coe.mpr (hanti (m + 1) μ)
      have a2 := NNReal.coe_le_coe.mpr (hanti m μ)
      linarith
    · funext μ
      have integer_matrix_one := house_zero_eq_zero_house_function_and_theta_polynomials m (by omega)
      have total_scale := house_zero_eq_zero_house_function_and_theta_polynomials (m + 1) (by omega)
      simp [error_bound_no_gamma, iterate_step_gap_bounds.error_bound_no_gamma, integer_matrix_one, total_scale, he₀]
  obtain ⟨hloc, hcard, hP⟩ := ht
  refine ⟨hloc, hcard, fun P h_weighted_homog_sum => ?_⟩
  obtain ⟨-, -, hn, hE⟩ := hP P h_weighted_homog_sum
  refine ⟨fun α => ?_, fun α m μ => ?_, hn, hE⟩
  · fin_cases α
    · exact hX
    · exact hY
  · fin_cases α
    · exact h_max_bound_3 m μ
    · exact h_card_sum_bound_2 m μ

theorem complex_log_bound_by_S_pow_30 {S G σ lam ρ₀ c : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) (imag_lower_bound : c ≤ S) (hG : 1 ≤ G)
    (h_log_nonneg_28 : Real.log G ≤ S) (hσ : 1 ≤ σ) (h_sigma_in_s : σ ≤ S) (is_homogeneous_2 : 1 ≤ lam) (k_mul_lam_div_le_g : lam ≤ G) (h_psi_prop_4 : 4 ≤ ρ₀)
    (hρ : ρ₀ ≤ 200 * S ^ 2) :
    2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G +
      c * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have h_log_g_nonneg : 0 ≤ Real.log G := Real.log_nonneg hG
  have l_pos : 0 ≤ Real.log (48 * lam * ρ₀) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (48 * lam * ρ₀) ≤ 47 + S + 200 * S ^ 2 := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have a1 : Real.log 48 ≤ 48 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log lam ≤ Real.log G := Real.log_le_log (by linarith) k_mul_lam_div_le_g
    have a3 : Real.log ρ₀ ≤ ρ₀ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have hS1 : 100 * S ≤ S ^ 2 := by nlinarith
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have hC : S ^ 3 + 8 * ρ₀ ≤ 17 * S ^ 3 := by nlinarith
  have hL' : Real.log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by nlinarith
  have t1 : 2 * (σ + 1) ≤ 2 * S + 2 := by linarith
  have t2 : 40 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 40 * (4 * S ^ 3) * S :=
    mul_le_mul (by linarith) h_log_nonneg_28 h_log_g_nonneg (by positivity)
  have sum_bounded_by_next_growth : (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ (17 * S ^ 3) * (202 * S ^ 2) :=
    mul_le_mul hC hL' l_pos (by positivity)
  have alg_dep_matroid_closure : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_power_bound_22 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e2 : 40 * (4 * S ^ 3) * S = 160 * S ^ 4 := by ring
  have g_inverse_lipschitz : (17 * S ^ 3) * (202 * S ^ 2) = 3434 * S ^ 5 := by ring
  have h_log_height_nonneg_3 : 0 ≤ 2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := by
    have : 0 ≤ 40 * (S ^ 3 + ρ₀ + 1) * Real.log G := mul_nonneg (by positivity) h_log_g_nonneg
    have : 0 ≤ (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := mul_nonneg (by positivity) l_pos
    linarith
  have hX : 2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ 4000 * S ^ 5 := by nlinarith
  have h_sq_le_pow4 : (4000 : ℝ) ≤ S ^ 24 := by
    calc (4000 : ℝ) ≤ 100 ^ 24 := by norm_num
      _ ≤ S ^ 24 := pow_le_pow_left₀ (by norm_num) hS 24
  have key : S * (4000 * S ^ 5) ≤ S ^ 30 := by
    have e : S ^ 30 = S ^ 6 * S ^ 24 := by ring
    have e' : S * (4000 * S ^ 5) = S ^ 6 * 4000 := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_left h_sq_le_pow4 (by positivity)
  have e : 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G +
      c * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) = c * (2 * (σ + 1) + 40 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀)) := by ring
  rw [e]
  calc _ ≤ S * (4000 * S ^ 5) := mul_le_mul imag_lower_bound hX h_log_height_nonneg_3 hS0.le
    _ ≤ S ^ 30 := key

theorem lambda_bounded_inequality {S G σ lam ρ₀ B c : ℝ} (hS : 100 ≤ S) (h_s_upper_bound : S ^ 50 ≤ G) (h_log_nonneg_28 : Real.log G ≤ S)
    (hσ : 1 ≤ σ) (h_sigma_in_s : σ ≤ S) (hc0 : 0 ≤ c) (imag_lower_bound : c ≤ S) (h_lam_nonneg : 0 ≤ lam) (k_mul_lam_div_le_g : lam ≤ G)
    (h_rho_lower : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B) (hB : B ≤ G) :
    lam * (B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  have hS0 : 0 < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have h_kernel_nonzero_3 : 100 * S ≤ S ^ 2 := by nlinarith
  have h_s_ge_ten : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) h_s_upper_bound
  have poly_bound_6 : 200 * S ^ 5 ≤ S ^ 10 := by
    have e : S ^ 10 = S ^ 5 * S ^ 5 := by ring
    have h5 : (200 : ℝ) ≤ S ^ 5 := by
      calc (200 : ℝ) ≤ 100 ^ 5 := by norm_num
        _ ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hS 5
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have wronskian_valuation_bounds : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) h_s_upper_bound
  have h_scale_lower : (100 : ℝ) ≤ G := le_trans (le_trans hS (le_self_pow₀ hS1 (by norm_num))) h_s_upper_bound
  have h_log_g_nonneg : 0 ≤ Real.log G := Real.log_nonneg wronskian_valuation_bounds
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have t1 : 2 * c * (σ + 1) ≤ 2 * S * (S + 1) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  have t2 : 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 40 * S * (4 * S ^ 3) * S :=
    mul_le_mul (mul_le_mul (by linarith) hA (by positivity) (by positivity)) h_log_nonneg_28 h_log_g_nonneg (by positivity)
  have alg_dep_matroid_closure : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have det_diophantine : S ^ 2 ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have h_power_bound_22 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have e2 : 2 * S * (S + 1) = 2 * S ^ 2 + 2 * S := by ring
  have g_inverse_lipschitz : 40 * S * (4 * S ^ 3) * S = 160 * S ^ 5 := by ring
  have hB' : B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ G ^ 2 := by nlinarith
  have b_nonneg : 0 ≤ B + 2 * c * (σ + 1) + 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G := by
    have : 0 ≤ 40 * c * (S ^ 3 + ρ₀ + 1) * Real.log G := mul_nonneg (by positivity) h_log_g_nonneg
    have : 0 ≤ 2 * c * (σ + 1) := by positivity
    linarith
  have e : G ^ 3 = G * G ^ 2 := by ring
  rw [e]
  exact mul_le_mul k_mul_lam_div_le_g hB' b_nonneg (by linarith)

end additive_combinatorics_sieve.Field.field_galois_approximation.measurable_sequence_inequalities

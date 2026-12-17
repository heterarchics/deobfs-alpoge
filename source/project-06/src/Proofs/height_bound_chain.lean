module
public import Proofs.cm_isogeny_height_bound
public import Proofs.j_invariant_height_bound
public import Proofs.valuation_height_log
public import Proofs.place_height_valuation
public import Proofs.height_one_valuation
public import Proofs.valuation_height_inequality_3
public import Proofs.recursive_height_bound
public import Proofs.prime_growth_lower_bound
public import Proofs.valuation_height_inequality_2
public import Proofs.log_power_valuation_bounds

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

theorem prime_power_lower_bound_negation {d : ℕ} (hd : 1 ≤ d) {D κ c h : ℝ} (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (hc : 0 ≤ c) (hh : 0 ≤ h) {p : ℕ} (hprime : p.Prime)
    (hp : cm_effective_bound d D κ c < p) (hH : h + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)) :
    ¬ (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * non_cm_effective_bound d D h * (h + log p ^ 3) := by
  intro hF
  obtain ⟨-, -, -, h_vanishing_graded⟩ := prime_lower_bound_from_growth_params hd hD hκ₁ hκ hc hp
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := log_p_lower_bound_valuation_height_bounds_5 hprime hη₁ h_vanishing_graded
  have hY : 1 ≤ ((1 + c) / (1 - 5 * κ / 6)) ^ 2 :=
    one_le_pow₀ ((one_le_div hη).2 (by linarith))
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have d_le_d_pow_six : (d : ℝ) ≤ (d : ℝ) ^ 6 := le_self_pow₀ hd₁ (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hX' : (d : ℝ) ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    calc (d : ℝ) = d * 1 * 1 * 1 := by ring
      _ ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by gcongr
  have hX : 10 ^ 50 * (d : ℝ) ≤
      10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    nlinarith
  have depth_bound_hypothesis := main_inequality_estimate_valuation_height_bounds_5 hd hD hc hη hη₁ hh hL hH
  have sieve_nonzero_cond := log_power_bound_valuation_height_bounds_5 hd hX (p := p) hp
  linarith

theorem height_bound_from_small_prime_sums_implies_lower_bound (hC : height_bound_from_small_prime_sums) : height_lower_bound_from_upper_valuation_height_bounds_5_3 := by
  intro F _ _ κ c hκ₁ hκ hc habc j p hp h_vanishing_graded hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := log_p_lower_bound_valuation_height_bounds_5 hp hη₁ h_vanishing_graded
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := height_nat_le_log_bound (F := F) 1728
        push_cast at h
        rw [h]
    have z_sub_x_ne_zero := log_1728_less_than_eight
    rw [le_div_iff₀ hη]
    have h_sub_ne_zero : (ht j + 1) * (1 - 5 * κ / 6) ≤ 9 := by nlinarith
    nlinarith
  · obtain ⟨sieve_bound, hj₁⟩ := not_or.1 hj
    have hM : 0 < ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hw := height_one_count_bound_via_good_reduction j p ⌈8 / (1 - 5 * κ / 6)⌉₊
    have hS' := size_bound_S_le_eta hη hh (by linarith) h_vanishing_graded hS
    have h_extra := kappa_ceiling_inequality hκ₁ hκ
    have hinv : (0 : ℝ) ≤ 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) := by positivity
    have h2 : (2 : ℝ) / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) =
        2 * (1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ)) := by ring
    have hε : 0 < (1 - 5 * κ / 6) / 10 ^ 4 := by positivity
    have hmono : 5 / 6 + 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4 ≤
        5 / 6 + 2 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + 2 * ((1 - 5 * κ / 6) / 10 ^ 4) := by
      rw [h2]
      linarith
    have hlt : κ * (5 / 6 + 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4) < 1 := by
      calc _ ≤ κ * (5 / 6 + 2 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) :=
            mul_le_mul_of_nonneg_left hmono (by linarith)
        _ ≤ 1 - 3 * (1 - 5 * κ / 6) / 5 := h_extra
        _ < 1 := by linarith
    have hb := hC F κ c habc (by linarith) j (6 * p) ⌈8 / (1 - 5 * κ / 6)⌉₊
      ((1 - 5 * κ / 6) / 10 ^ 4)
      sieve_bound hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) hM (hw.trans hS') hlt
    exact single_height_bound_log hκ₁ hκ hc hL hb

private lemma height_one_spectrum_bound_valuation_height_bounds_5_4 (hR : height_bound_conjecture_valuation_height_bounds_5_3) {F : Type} [Field F] [NumberField F]
    {κ c : ℝ} (habc : height_bound_condition_valuation_height_bounds_5 F κ c) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (j j' : F) {p M : ℕ}
    (hp : p.Prime) (hM : 1 ≤ M) :
    ht j ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j + restricted_height_sum_two_j M p j j' +
      sum_abs_norms_div_degree {v : HeightOneSpectrum (𝓞 F) | valuation_log_at v j' ≤ -(M : ℤ)} + 2 * log 1728) + c +
        log 1728 := by
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  have hP : 0 ≤ restricted_height_sum_two_j M p j j' :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hQ : 0 ≤ sum_abs_norms_div_degree {v : HeightOneSpectrum (𝓞 F) | valuation_log_at v j' ≤ -(M : ℤ)} :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have reduction_coordinate_height_dichotomy : 0 ≤ log ((6 * p : ℕ) : ℝ) := log_natCast_nonneg _
  have hl : 0 ≤ log (1728 : ℝ) := log_nonneg (by norm_num)
  have m_pos_x : (0 : ℝ) ≤ 5 / 6 + 1 / (M : ℝ) := by positivity
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := height_nat_le_log_bound (F := F) 1728
        push_cast at h
        rw [h]
    have : 0 ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        restricted_height_sum_two_j M p j j' +
          sum_abs_norms_div_degree {v : HeightOneSpectrum (𝓞 F) | valuation_log_at v j' ≤ -(M : ℤ)} + 2 * log 1728) := by
      have := mul_nonneg m_pos_x hh
      positivity
    linarith
  · obtain ⟨sieve_bound, hj₁⟩ := not_or.1 hj
    have log_height_division_bound := ht_div_le_add_log j 1728 (by norm_num)
    push_cast at log_height_division_bound
    have hx₀ : j / 1728 ≠ 0 := div_ne_zero sieve_bound (by norm_num)
    have hx₁ : j / 1728 ≠ 1 := fun h ↦ hj₁ ((div_eq_one_iff_eq (by norm_num)).1 h)
    have ha := habc (j / 1728) hx₀ hx₁
    have hr := hR F j (6 * p) M sieve_bound hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) (by omega)
    have hw := main_height_inequality_valuation_height_bounds_5 j j' p M hM
    have : normalized_varying_places_height (j / 1728) ≤ log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        restricted_height_sum_two_j M p j j' +
          sum_abs_norms_div_degree {v : HeightOneSpectrum (𝓞 F) | valuation_log_at v j' ≤ -(M : ℤ)} +
          2 * log 1728 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hκ]

theorem height_bound_main_proposition_valuation_height_bounds_5_2 (hR : height_bound_conjecture_valuation_height_bounds_5_3) : height_bound_main_proposition_valuation_height_bounds_5_3 := by
  intro F _ _ κ c hκ₁ hκ hc habc j₁ j₂ p hp h_vanishing_graded hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := log_p_lower_bound_valuation_height_bounds_5 hp hη₁ h_vanishing_graded
  have hh₁ : 0 ≤ ht j₁ := div_nonneg (Height.zero_le_logHeight₁ j₁) (Nat.cast_nonneg _)
  have hh₂ : 0 ≤ ht j₂ := div_nonneg (Height.zero_le_logHeight₁ j₂) (Nat.cast_nonneg _)
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hP := size_bound_S_le_eta hη (add_nonneg hh₁ hh₂) (by linarith) h_vanishing_graded hS
  have hb₁ := height_one_spectrum_bound_valuation_height_bounds_5_4 hR habc (by linarith) hc j₁ j₂ hp hM
  have hb₂ := height_one_spectrum_bound_valuation_height_bounds_5_4 hR habc (by linarith) hc j₂ j₁ hp hM
  rw [symmetric_valuation_height_bounds_5] at hb₂
  exact double_height_bound_log hκ₁ hκ hc hL hh₁ hh₂ hP (height_lower_bound_large_valuation j₁ hM)
    (height_lower_bound_large_valuation j₂ hM) hb₁ hb₂

private lemma number_field_degree_discriminant_lower_bound (F : Type) [Field F] [NumberField F] :
    1 ≤ finrank ℚ F ∧ (1 : ℝ) ≤ |(discr F : ℝ)| := by
  refine ⟨Module.finrank_pos, ?_⟩
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem chain_to_final_result_valuation_height_bounds_5_4 : chain_to_final_result_valuation_height_bounds_5_3 := by
  intro hH hS h_extra_hypothesis_2 F _ _ κ c hκ₁ hκ hc habc W σ p hΔ preservation hp hp'
  by_contra h_det_norm_lower_bound
  obtain ⟨hd, hD⟩ := number_field_degree_discriminant_lower_bound F
  obtain ⟨-, lam_ge_hundred, hM2, h_vanishing_graded⟩ := prime_lower_bound_from_growth_params hd hD hκ₁ hκ hc hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_approx_bound_12 := hH F κ c hκ₁ hκ hc habc (j_invariant_variant W) p hp h_vanishing_graded
    (hS F W σ p _ hΔ preservation hp lam_ge_hundred hM hM2 h_det_norm_lower_bound)
  have hh : 0 ≤ ht (j_invariant_variant W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + c) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  exact prime_power_lower_bound_negation hd hD hκ₁ hκ hc hh hp hp' (by linarith) (h_extra_hypothesis_2 F W σ p hΔ preservation hp h_det_norm_lower_bound)

theorem prop_chain_to_cm_isogeny_class_condition : cm_isogeny_class_condition_implication_chain := by
  intro h_growth_conditions h_total_deg_zero h_intro_5 h_sum_bound_17 h_p_bound_3 poly_eval_hypothesis F _ _ κ c hκ₁ hκ hc habc W₁ W₂ p hΔ₁ delta_ne_zero hp hp' hcong
  obtain ⟨hd, hD⟩ := number_field_degree_discriminant_lower_bound F
  obtain ⟨h_pow_bound_9, lam_ge_hundred, hM2, h_vanishing_graded⟩ := prime_lower_bound_from_growth_params hd hD hκ₁ hκ hc hp'
  by_cases hnl : no_nontrivial_lattice_scaling W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h_approx_bound_12 := h_sum_bound_17 F κ c hκ₁ hκ hc habc (j_invariant_variant W₁) (j_invariant_variant W₂) p hp h_vanishing_graded
      (h_intro_5 F W₁ W₂ p _ hΔ₁ delta_ne_zero hnl hp lam_ge_hundred hM hM2 hcong)
    have hh₁ : 0 ≤ ht (j_invariant_variant W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (j_invariant_variant W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    exact prime_power_lower_bound_negation hd hD hκ₁ hκ hc (add_nonneg hh₁ hh₂) hp hp' (by linarith)
      (h_total_deg_zero F W₁ W₂ p _ hΔ₁ delta_ne_zero hnl hp hcong rfl)
  · exact poly_eval_hypothesis F W₁ W₂ hΔ₁ delta_ne_zero (h_p_bound_3 F W₁ W₂ p hΔ₁ delta_ne_zero hp h_pow_bound_9 hcong hnl fun preservation ↦
      h_growth_conditions F κ c hκ₁ hκ hc habc W₁ (Classical.arbitrary _) p hΔ₁ (preservation _) hp hp')

end valuation_height_bounds_3

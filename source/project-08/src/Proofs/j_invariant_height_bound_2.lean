module

public import Proofs.torsion_height_diophantine

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_neg_iff_gt_one_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    local_deficiency v x < 0 ↔ 1 < v.valuation F x := by
  by_cases hx : v.valuation F x = 0
  · simp [local_deficiency, hx]
  · rw [local_deficiency, neg_lt_zero, WithZero.lt_log_iff_exp_lt hx, WithZero.exp_zero]

private lemma weight_of_six_nonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ local_deficiency v (6 : F) := by
  have h : v.valuation F (6 : F) ≤ 1 := by
    exact_mod_cast v.valuation_le_one (K := F) (6 : 𝓞 F)
  rw [local_deficiency, neg_nonneg]
  by_cases h0 : v.valuation F (6 : F) = 0
  · simp [h0]
  · rwa [WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

private lemma prime_integer_inequality {p : ℕ} (hp : p.Prime) {o r s : ℤ} (hs : 0 ≤ s)
    (h₀ : 0 ≤ o → r ≤ 12 * (p - 1) * s)
    (h₁ : o < 0 → r ≤ (p - 1) * o ∨ p * r = -(p - 1) * o) :
    (p + 1) * (if o < 0 then 1 else 0) ≤ 2 * max (-o) 0 - r + 12 * (p - 1) * s := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have h12 : 0 ≤ 12 * ((p : ℤ) - 1) * s := mul_nonneg (by linarith) hs
  split_ifs with ho
  · rw [max_eq_left (by omega)]
    rcases h₁ ho with h | h
    · nlinarith
    · have hcop : IsCoprime (p : ℤ) (p - 1) := ⟨1, -1, by ring⟩
      obtain ⟨m, hm⟩ : (p : ℤ) ∣ -o := hcop.dvd_of_dvd_mul_left ⟨r, by linarith⟩
      have hr : r = (p - 1) * m := by
        refine mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) ?_
        rw [h, neg_mul, ← mul_neg, hm]
        ring
      have hm1 : 1 ≤ m := by nlinarith
      rw [hm, hr]
      nlinarith
  · rw [max_eq_right (by omega)]
    linarith [h₀ (by omega)]
private lemma height_upper_bound_diophantine_approximation_and_torsion (hsum : flat_valuation_identities) {B : ℝ} {p : ℕ} {j ρ : F}
    (hp : p.Prime) (hρ : ρ ≠ 0) (add_order_eq_n : ∀ w, valuation_bound_rho_in_terms_of_j p j ρ w)
    (h_next_component : ∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) :
    j_point_height j ≤ 2 / (p + 1) * ht j + (|log B| + 12 + 12 * log 6) := by
  obtain ⟨h_filter_cond, -, h_coeff_vanishes⟩ := hsum F j
  obtain ⟨h_third_component_3, valuation_sum_eq_log, -⟩ := hsum F ρ
  obtain ⟨term_qvgrlj, h_sum_witness, -⟩ := hsum F 6
  have h_sum_witness := h_sum_witness (by norm_num)
  have valuation_sum_eq_log := valuation_sum_eq_log hρ
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hL : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  set S := ((h_filter_cond.union h_third_component_3).union term_qvgrlj).toFinset
  have hS : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ,
      (∀ v, f v ≠ 0 → local_deficiency v j ≠ 0 ∨ local_deficiency v ρ ≠ 0 ∨ local_deficiency v (6 : F) ≠ 0) →
      ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v boolean_component_weight => by
      simp only [S, Set.Finite.coe_toFinset, Set.mem_union, Function.mem_support]
      rcases hf v boolean_component_weight with h | h | h <;> tauto
  have sum_valuation_eq : ∑ᶠ (v) (_ : 1 < v.valuation F j), L v =
      ∑ v ∈ S, if local_deficiency v j < 0 then L v else 0 := by
    simp_rw [finsum_eq_if, ← valuation_neg_iff_gt_one_valuation_height_bounds_5]
    refine hS _ fun v boolean_component_weight => Or.inl ?_
    split_ifs at boolean_component_weight with h
    · exact h.ne
    · exact absurd rfl boolean_component_weight
  have tsum_deficiency_eq_finsum : ∑ᶠ v, max (-(local_deficiency v j : ℝ)) 0 * L v = ∑ v ∈ S, max (-(local_deficiency v j : ℝ)) 0 * L v :=
    hS _ fun v boolean_component_weight => Or.inl fun h => boolean_component_weight (by simp [h])
  have h_finite_sum_eq : ∑ᶠ v, (local_deficiency v ρ : ℝ) * L v = ∑ v ∈ S, (local_deficiency v ρ : ℝ) * L v :=
    hS _ fun v boolean_component_weight => Or.inr (Or.inl fun h => boolean_component_weight (by simp [h]))
  have h_finsupp_sum_eq : ∑ᶠ v, (local_deficiency v (6 : F) : ℝ) * L v = ∑ v ∈ S, (local_deficiency v (6 : F) : ℝ) * L v :=
    hS _ fun v boolean_component_weight => Or.inr (Or.inr fun h => boolean_component_weight (by simp [h]))
  have existence_special_eigenvector : ∀ v, ((p : ℝ) + 1) * (if local_deficiency v j < 0 then L v else 0) ≤
      2 * (max (-(local_deficiency v j : ℝ)) 0 * L v) - (local_deficiency v ρ : ℝ) * L v +
        12 * (p - 1) * ((local_deficiency v (6 : F) : ℝ) * L v) := by
    intro v
    have hz := Int.cast_le (R := ℝ).2 (prime_integer_inequality hp (weight_of_six_nonneg v) (add_order_eq_n v).1 (add_order_eq_n v).2)
    push_cast at hz
    have := mul_le_mul_of_nonneg_right hz (hL v)
    split_ifs at this ⊢ <;> linarith
  have key := Finset.sum_le_sum fun v (_ : v ∈ S) => existence_special_eigenvector v
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← sum_valuation_eq, ← tsum_deficiency_eq_finsum, ← h_finite_sum_eq, ← h_finsupp_sum_eq, h_sum_witness, valuation_sum_eq_log] at key
  set d : ℝ := (finrank ℚ F : ℝ) with d_finrank
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have hcard : ∀ c : ℝ, ∑ _σ : F →+* ℂ, c = d * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  have reduction_coordinate_height_dichotomy : ∑ σ : F →+* ℂ, log ‖σ 6‖ = d * log 6 := by
    rw [← hcard]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_ofNat]
    norm_num
  have hσ : ∀ σ : F →+* ℂ, -log ‖σ ρ‖ ≤ log B + 12 * log p + log (max 1 ‖σ j‖) := by
    intro σ
    have hn : 0 < ‖σ ρ‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hρ)
    have hM : 0 < max 1 ‖σ j‖ := lt_max_of_lt_left one_pos
    have hpp : (0 : ℝ) < (p : ℝ) ^ 12 := pow_pos (Nat.cast_pos.2 hp.pos) 12
    have hX : 0 < (p : ℝ) ^ 12 * (max 1 ‖σ j‖ * ‖σ ρ‖) := mul_pos hpp (mul_pos hM hn)
    have h1 : 1 ≤ B * ((p : ℝ) ^ 12 * (max 1 ‖σ j‖ * ‖σ ρ‖)) := by
      simpa only [mul_assoc] using h_next_component σ
    have hB : 0 < B := (pos_iff_pos_of_mul_pos (one_pos.trans_le h1)).2 hX
    have nonvanishing_log_representation := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul hB.ne' hX.ne', Real.log_mul hpp.ne' (mul_pos hM hn).ne',
      Real.log_mul hM.ne' hn.ne', Real.log_pow] at nonvanishing_log_representation
    push_cast at nonvanishing_log_representation
    linarith
  have num_den_bound : -∑ σ : F →+* ℂ, log ‖σ ρ‖ ≤
      d * (log B + 12 * log p) + ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) := by
    rw [← Finset.sum_neg_distrib, ← hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => by linarith [hσ σ]
  have h_sum_log_nonneg : 0 ≤ ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) :=
    Finset.sum_nonneg fun σ _ => Real.log_nonneg (le_max_left _ _)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h_log_le_pj : log p ≤ p - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_minkowski_approx : 0 ≤ log (6 : ℝ) := Real.log_nonneg (by norm_num)
  have hK : log B + 12 * log p + 12 * (p - 1) * log 6 ≤
      (p + 1) * (|log B| + 12 + 12 * log 6) := by
    nlinarith [le_abs_self (log B), abs_nonneg (log B)]
  have h_log_le_linear := mul_le_mul_of_nonneg_left hK hd.le
  rw [reduction_coordinate_height_dichotomy] at key
  rw [j_point_height, ht, ← d_finrank, div_le_iff₀ hd]
  have hsplit : (2 / ((p : ℝ) + 1) * (Height.logHeight₁ j / d) + (|log B| + 12 + 12 * log 6)) *
      d = (2 * Height.logHeight₁ j + d * ((p + 1) * (|log B| + 12 + 12 * log 6))) / (p + 1) := by
    field_simp
  rw [hsplit, le_div_iff₀ (by positivity)]
  nlinarith

private lemma log_constant_upper_bound :
    |log (two_pow_62 : ℝ)| + 12 + 12 * log 6 ≤ constant_eighty := by
  have h_lambda_shrink : log (two_pow_62 : ℝ) = 62 * log 2 := by
    rw [two_pow_62, Nat.cast_pow, Real.log_pow]
    norm_num
  have reduction_coordinate_height_dichotomy : log ((6 : ℝ) ^ 12) ≤ log ((2 : ℝ) ^ 32) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at reduction_coordinate_height_dichotomy
  have h2 := Real.log_two_lt_d9
  rw [h_lambda_shrink, abs_of_pos (by positivity), constant_eighty]
  push_cast at reduction_coordinate_height_dichotomy ⊢
  linarith

theorem main_implication_three_with_explicit_constants : main_implication_3_diophantine_approximation_and_torsion := by
  intro hsum F _ _ p j ρ hp _ hρ add_order_eq_n h_next_component
  refine (height_upper_bound_diophantine_approximation_and_torsion hsum hp hρ add_order_eq_n h_next_component).trans ?_
  gcongr
  exact log_constant_upper_bound

end valuation_height_bounds_4.diophantine_approximation_and_torsion

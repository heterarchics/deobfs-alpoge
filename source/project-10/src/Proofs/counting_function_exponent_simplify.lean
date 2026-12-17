module
public import Proofs.multiplicative_function_conjectures

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private theorem lower_bound_on_counting_function_weierstrass_curve_modular_arithmetic (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    large_prime_factor_product A B ≤ product_of_powers_times_opaque f A B :=
  Nat.le_mul_of_pos_left _ (by positivity)

private theorem finite_of_bounded_cardinality {s : Set (ℤ × ℤ)} (c : ℝ)
    (h : ∀ t : Finset (ℤ × ℤ), ↑t ⊆ s → (t.card : ℝ) ≤ c) : s.Finite := by
  by_contra hs
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := Set.Infinite.exists_subset_card_eq hs (⌊c⌋₊ + 1)
  have hc := h t height_one_spectrum_of_maximal
  rw [ht] at hc
  push_cast at hc
  linarith [Nat.lt_floor_add_one c]

private theorem power_exponent_simplify_37_45 {X : ℝ} (hX : 0 < X) :
    (X ^ ((1 : ℝ) / 90)) ^ 14 * X ^ ((2 : ℝ) / 3) = X ^ ((37 : ℝ) / 45) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
  norm_num

private theorem power_exponent_simplify_neg_1_3240 {X : ℝ} (hX : 0 ≤ X) :
    (X ^ ((1 : ℝ) / 90)) ^ (-(1 : ℝ) / 36) = X ^ (-(1 : ℝ) / 3240) := by
  rw [← Real.rpow_mul hX]
  norm_num

theorem prop_implication_g_weierstrass_curve_modular_arithmetic_3 : prop_implication_g_weierstrass_curve_modular_arithmetic_2 := by
  intro h_intro_var_13 h_change_vars C₁ C₂ intro_3 h_zero_locus_line h_aux_4 f hf n X hX
  classical
  have h_x_nonneg : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hsub : ∀ q ∈ counting_set_with_f_bound f X, no_high_power_divisibility q.1 q.2 ∧ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧
      (large_prime_factor_product q.1 q.2 : ℝ) ≤ X := fun q ⟨hr, hd, hc⟩ =>
    ⟨hr, hd, le_trans (by exact_mod_cast lower_bound_on_counting_function_weierstrass_curve_modular_arithmetic f q.1 q.2) hc⟩
  have hfin : (counting_set_with_f_bound f X).Finite :=
    finite_of_bounded_cardinality _ fun t ht => intro_3 0 X hX t fun q hq => hsub q (ht hq)
  refine ⟨hfin, ?_⟩
  let low : ℤ × ℤ → Prop := fun q => ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2
  have hcard : ((counting_set_with_f_bound f X).ncard : ℝ) =
      (hfin.toFinset.filter low).card + (hfin.toFinset.filter fun q => ¬ low q).card := by
    rw [Set.ncard_eq_toFinset_card _ hfin,
      ← Finset.card_filter_add_card_filter_not (s := hfin.toFinset) low]
    push_cast
    rfl
  set Y : ℝ := X ^ ((1 : ℝ) / 90) with h_y_def_3
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by norm_num)
  have hYX : Y ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1 : ℝ) / 90 ≤ 1)).trans_eq
      (Real.rpow_one X)
  have ideal_restriction_norm_bound := h_aux_4 f hf (3 * n + 2) X Y hY hYX (hfin.toFinset.filter low) fun q => by
    simp [low]
  have h_pow_bound_5 := h_zero_locus_line n X hX (hfin.toFinset.filter fun q => ¬ low q) fun q hq => by
    obtain ⟨q_in_set, hq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr, hd, hc⟩ := hsub q (hfin.mem_toFinset.mp q_in_set)
    exact ⟨hr, hd, hc, not_le.mp hq⟩
  have htail := (h_intro_var_13 f hf).2 Y hY
  obtain ⟨-, hA₁, a1_def, -⟩ := h_change_vars 1 (Or.inl rfl)
  obtain ⟨-, hA₂, max_a2_def, -⟩ := h_change_vars (-1) (Or.inr rfl)
  have exp_nilpotent_intertiner : (5 : ℝ) / 6 + 3 / (((3 * n + 2 : ℕ) : ℝ) + 1) = 5 / 6 + 1 / ((n : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  set E : ℝ := X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))
  have hle : ∀ a : ℝ, a ≤ 5 / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1) → X ^ a ≤ E :=
    fun a ha => Real.rpow_le_rpow_of_exponent_le hX ha
  have h_intro_var_6 : Y ^ 14 * X ^ ((2 : ℝ) / 3) ≤ E := by
    rw [h_y_def_3, power_exponent_simplify_37_45 h_x_nonneg]
    exact hle _ (by linarith)
  have h_valuation_six : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) = E := by
    rw [h_y_def_3, power_exponent_simplify_neg_1_3240 h_x_nonneg.le, ← Real.rpow_add h_x_nonneg]
    congr 1
    ring
  have hhead : Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6) ≤ E := by
    rw [h_y_def_3, power_exponent_simplify_neg_1_3240 h_x_nonneg.le, ← Real.rpow_add h_x_nonneg]
    exact hle _ (by linarith)
  have h_k_g_snd : X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) ≤ E := hle _ (by linarith)
  rw [exp_nilpotent_intertiner, mul_assoc _ (X ^ _) (Y ^ _), h_valuation_six] at ideal_restriction_norm_bound
  have hmid : |archimedean_constant * ((∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, counting_function_weierstrass_curve_modular_arithmetic f m) -
      ∏' p : Nat.Primes, local_factor_weierstrass_curve_modular_arithmetic f p) * X ^ ((5 : ℝ) / 6)| ≤ 2 * constant_six_seventeen_three_twentyforty * E := by
    have hT : 0 ≤ archimedean_constant := by unfold archimedean_constant; linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hT, abs_of_nonneg (Real.rpow_nonneg h_x_nonneg.le _)]
    calc archimedean_constant * |(∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, counting_function_weierstrass_curve_modular_arithmetic f m) -
          ∏' p : Nat.Primes, local_factor_weierstrass_curve_modular_arithmetic f p| * X ^ ((5 : ℝ) / 6)
        ≤ 2 * (constant_six_seventeen_three_twentyforty * Y ^ (-(1 : ℝ) / 36)) * X ^ ((5 : ℝ) / 6) := by
          gcongr
          unfold archimedean_constant
          linarith
      _ = 2 * constant_six_seventeen_three_twentyforty * (Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6)) := by ring
      _ ≤ 2 * constant_six_seventeen_three_twentyforty * E := mul_le_mul_of_nonneg_left hhead (by positivity)
  have trans_mul_le := h_pow_bound_5.trans (mul_le_mul_of_nonneg_left h_k_g_snd (by positivity))
  rw [hcard, E_product]
  push_cast [global_bound_expression]
  rw [abs_le] at ideal_restriction_norm_bound hmid ⊢
  constructor <;> nlinarith [ideal_restriction_norm_bound.1, ideal_restriction_norm_bound.2, hmid.1, hmid.2, trans_mul_le, h_intro_var_6,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.filter (fun q => ¬ low q) hfin.toFinset).card : ℝ))]

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

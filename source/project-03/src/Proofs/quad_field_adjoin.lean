module
public import Proofs.quadratic_field_height_bounds_5
public import Proofs.quadratic_field_height
public import Proofs.field_discriminant_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open NumberField Module Height diophantine_approximation_height_bounds

private theorem adjoin_irrational_quadratic_is_top {K : Type} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {y : K} (hy : ∀ q : ℚ, y ≠ q) :
    IntermediateField.adjoin ℚ ({y} : Set K) = ⊤ := by
  have : IsSimpleOrder (IntermediateField ℚ K) :=
    IntermediateField.isSimpleOrder_of_finrank_prime ℚ K (hK ▸ Nat.prime_two)
  refine (eq_bot_or_eq_top (IntermediateField.adjoin ℚ ({y} : Set K))).resolve_left fun h => ?_
  have hmem : y ∈ (⊥ : IntermediateField ℚ K) := h ▸ IntermediateField.mem_adjoin_simple_self ℚ y
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  exact hy q (by simpa using hq.symm)

theorem discriminant_height_bound_instance : discriminant_bound_implication_quadratic_field_height_bounds := by
  intro hS K _ _ x hK hx
  obtain ⟨h_coeff_bound_4, D, hD, hint, h_divisor_exists_2⟩ := hS K x
  set H := mulHeight₁ x with h_height_def_2
  have hH : 1 ≤ H := one_le_mulHeight₁ x
  have hy : ∀ q : ℚ, (D : K) * x ≠ q := by
    intro q hq
    refine hx (q / D) ?_
    rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff (by exact_mod_cast hD.ne'), mul_comm, hq]
  have hbound : ∀ φ : K →+* ℂ, ‖φ ((D : K) * x)‖ ≤ H ^ 2 := by
    intro φ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
    exact mul_le_mul h_divisor_exists_2 ((norm_embedding_le_house x φ).trans h_coeff_bound_4) (norm_nonneg _)
      (by linarith)
  have hdisc := field_discriminant_upper_bound_valuation_height_bounds_5_2 K _ (H ^ 2) (one_le_pow₀ hH) hint
    (adjoin_irrational_quadratic_is_top hK hy) hbound
  have log_bound_3 : Real.log H = 2 * ht x := by
    rw [h_height_def_2, mulHeight_eq_exp_finrank_height, hK, Real.log_exp]
    norm_num
  have log_product_eq_2 : Real.log (2 * H ^ 2) = Real.log 2 + 2 * Real.log H := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    norm_num
  rw [hK, log_product_eq_2, log_bound_3, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) = 2 by norm_num] at hdisc
  linarith [Real.log_two_lt_d9]

end valuation_height_bounds_3.quadratic_field_height_bounds

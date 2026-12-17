module

public import Proofs.bivariate_counting_estimate

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private theorem finite_set_sign_filter {V Z : ℝ} {m : ℕ} {a b : ℤ} {S : Finset (ℤ × ℤ)}
    (hS : ∀ q : ℤ × ℤ, q ∈ S ↔ elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧ ((|elliptic_curve_discriminant q.1 q.2| : ℤ) : ℝ) ≤ V ∧
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m])
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ((S.filter fun q => 0 < σ * elliptic_curve_discriminant q.1 q.2 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      {q : ℤ × ℤ | q ∈ integer_discriminant_set σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]} := by
  ext q
  have habs : 0 < σ * elliptic_curve_discriminant q.1 q.2 → |elliptic_curve_discriminant q.1 q.2| = σ * elliptic_curve_discriminant q.1 q.2 := by
    rcases hσ with rfl | rfl <;> intro h
    · rw [one_mul] at h ⊢; exact abs_of_pos h
    · rw [neg_one_mul] at h ⊢; exact abs_of_neg (neg_pos.mp h)
  simp only [Finset.coe_filter, hS, integer_discriminant_set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨-, hV, morphism_evaluation_at_points, ha, hb⟩, hpos⟩
    exact ⟨⟨hpos, habs hpos ▸ hV, morphism_evaluation_at_points⟩, ha, hb⟩
  · rintro ⟨⟨hpos, hV, morphism_evaluation_at_points⟩, ha, hb⟩
    refine ⟨⟨fun h => ?_, habs hpos ▸ hV, morphism_evaluation_at_points, ha, hb⟩, hpos⟩
    rw [h, mul_zero] at hpos
    exact lt_irrefl 0 hpos

theorem lift_preserves_finite_cardinality_bound_weierstrass_curve_modular_arithmetic : main_estimate_implication := by
  intro bounded_dep_constant ha_applied V Z hV v_measurable_wrt_z morphism_evaluation_at_points m hm a b S hS
  have h1 := ha_applied 1 (Or.inl rfl)
  have h2 := ha_applied (-1) (Or.inr rfl)
  have h_last_result : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow morphism_evaluation_at_points (by norm_num)
  have house_nonneg_house_function_and_theta_polynomials : 0 ≤ V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6) := by positivity
  rcases lt_or_ge V 1 with hV1 | hV1
  · have hS0 : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
      obtain ⟨kernel_nonzero, hle, -⟩ := (hS q).mp hq
      have : (1 : ℝ) ≤ ((|elliptic_curve_discriminant q.1 q.2| : ℤ) : ℝ) := by
        exact_mod_cast Int.one_le_abs kernel_nonzero
      linarith
    have exponential_inverse_for_level_two : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
    have h_v_rpow_bound : V ^ ((5 : ℝ) / 6) ≤ 1 := Real.rpow_le_one hV.le hV1.le (by norm_num)
    have h_sum_bound_8 : 0 ≤ archimedean_constant * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2 := by
      unfold archimedean_constant; have := h1.2.1; have := h2.2.1; positivity
    have log_bound : archimedean_constant * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      unfold archimedean_constant
      nlinarith [h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1, Real.rpow_nonneg hV.le ((5 : ℝ) / 6)]
    rw [hS0, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg h_sum_bound_8]
    linarith
  · have hcard : (S.card : ℝ) =
        ({q : ℤ × ℤ | q ∈ integer_discriminant_set 1 V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard : ℕ) +
        ({q : ℤ × ℤ | q ∈ integer_discriminant_set (-1) V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard :
          ℕ) := by
      rw [← finite_set_sign_filter hS 1 (Or.inl rfl), ← finite_set_sign_filter hS (-1) (Or.inr rfl),
        Set.ncard_coe_finset, Set.ncard_coe_finset, ← Nat.cast_add]
      congr 1
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext q
        simp only [Finset.mem_union, Finset.mem_filter, one_mul, neg_one_mul, neg_pos]
        constructor
        · intro hq
          rcases lt_trichotomy (elliptic_curve_discriminant q.1 q.2) 0 with h | h | h
          · exact Or.inr ⟨hq, h⟩
          · exact absurd h ((hS q).mp hq).1
          · exact Or.inl ⟨hq, h⟩
        · rintro (⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
      · rw [Finset.disjoint_filter]
        intro q _ h
        simp only [neg_one_mul, neg_pos, not_lt]
        exact (one_mul (elliptic_curve_discriminant q.1 q.2) ▸ h).le
    have e1 := bounded_dep_constant 1 (Or.inl rfl) V Z hV1 v_measurable_wrt_z m hm a b
    have e2 := bounded_dep_constant (-1) (Or.inr rfl) V Z hV1 v_measurable_wrt_z m hm a b
    rw [hcard, archimedean_constant, add_mul, add_div]
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

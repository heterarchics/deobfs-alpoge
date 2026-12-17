module
public import Proofs.discriminant_volume_counting

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

private lemma set_subset_of_integer_box (σ : ℤ) (X Z : ℝ) :
    integer_discriminant_set σ X Z ⊆
      Set.Icc (-(⌈Z⌉₊ : ℤ)) ⌈Z⌉₊ ×ˢ Set.Icc (-(⌈X + 4 * Z⌉₊ : ℤ)) ⌈X + 4 * Z⌉₊ := by
  rintro ⟨A, B⟩ ⟨hpos, hX, morphism_evaluation_at_points⟩
  have hσ : σ ≠ 0 := by rintro rfl; simp at hpos
  have hD : |elliptic_curve_discriminant A B| ≤ σ * elliptic_curve_discriminant A B :=
    calc |elliptic_curve_discriminant A B| ≤ |σ| * |elliptic_curve_discriminant A B| :=
          le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hσ)
      _ = σ * elliptic_curve_discriminant A B := by rw [← abs_mul, abs_of_pos hpos]
  have hA : |A| ≤ |A| ^ 3 := by
    rcases eq_or_ne A 0 with rfl | h
    · simp
    · exact le_self_pow₀ (Int.one_le_abs h) (by norm_num)
  have hB : |B| ≤ |elliptic_curve_discriminant A B| + 4 * |A| ^ 3 := by
    have h_exp_lower_bound : 27 * B ^ 2 = elliptic_curve_discriminant A B - 4 * A ^ 3 := by unfold elliptic_curve_discriminant; ring
    have hsq : |B| ≤ B ^ 2 := by rw [← sq_abs]; exact Int.le_self_sq _
    have h_poly_ineq : -(4 * A ^ 3) ≤ 4 * |A| ^ 3 := by
      have := neg_abs_le (A ^ 3); rw [abs_pow] at this; linarith
    have := le_abs_self (elliptic_curve_discriminant A B)
    linarith [sq_nonneg B]
  have hA' : ((|A| : ℤ) : ℝ) ≤ ⌈Z⌉₊ :=
    ((Int.cast_le.mpr hA).trans (by exact_mod_cast morphism_evaluation_at_points)).trans (Nat.le_ceil Z)
  have hB' : ((|B| : ℤ) : ℝ) ≤ ⌈X + 4 * Z⌉₊ := by
    refine le_trans ?_ (Nat.le_ceil _)
    have h1 : ((|elliptic_curve_discriminant A B| : ℤ) : ℝ) ≤ X := (Int.cast_le.mpr hD).trans hX
    have h2 : ((|A| ^ 3 : ℤ) : ℝ) ≤ Z := by exact_mod_cast morphism_evaluation_at_points
    have h3 : ((|B| : ℤ) : ℝ) ≤ ((|elliptic_curve_discriminant A B| + 4 * |A| ^ 3 : ℤ) : ℝ) := Int.cast_le.mpr hB
    push_cast at h1 h2 h3 ⊢
    linarith
  exact ⟨abs_le.mp (by exact_mod_cast hA'), abs_le.mp (by exact_mod_cast hB')⟩

theorem integer_discriminant_set_finiteness : set_finiteness := fun σ X Z =>
  ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (set_subset_of_integer_box σ X Z)

end valuation_height_bounds_4.abc_discriminant_gcd

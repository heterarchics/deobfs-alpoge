module
public import Proofs.schwarz_lemma_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler

private lemma nonarchimedean_inverse_factorial_bound {F : Type} [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w) {L j : ℕ} (hj : j ≤ L) : w (j : F)⁻¹ ≤ w (L.factorial : F)⁻¹ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  · obtain ⟨k, hk⟩ := Nat.dvd_factorial hj0 hj
    have transition_matrix_existence : k ≠ 0 := by
      rintro rfl
      exact Nat.factorial_ne_zero L (by simpa using hk)
    have h_remaining_4 : (j : F) ≠ 0 := by exact_mod_cast hj0.ne'
    have h_norm_ne_zero : (k : F) ≠ 0 := by exact_mod_cast transition_matrix_existence
    have heq : (j : F)⁻¹ = (k : F) * (L.factorial : F)⁻¹ := by
      rw [hk]
      push_cast
      field_simp
    rw [heq, map_mul]
    have from_membership : w (k : F) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hw
    calc w (k : F) * w (L.factorial : F)⁻¹ ≤ 1 * w (L.factorial : F)⁻¹ :=
          mul_le_mul_of_nonneg_right from_membership (w.nonneg _)
      _ = w (L.factorial : F)⁻¹ := one_mul _

theorem theta_bound_existence_instance : theta_bound_existence_heights_valuations_kahler := by
  intro F _ _ w L l hw
  have hN : ((2 ^ l * L.factorial ^ l : ℕ) : F) = (2 : F) ^ l * (L.factorial : F) ^ l := by
    push_cast
    ring
  have hmax : ∀ x y : ℝ, max 1 x ≤ max 1 y * max 1 x := fun x y =>
    le_mul_of_one_le_left (le_trans zero_le_one (le_max_left _ _)) (le_max_left _ _)
  rcases hw with hna | gauss_theta_result
  · refine ⟨max 1 (w (L.factorial : F)⁻¹), le_max_left _ _, Or.inl hna, fun j hj =>
      (nonarchimedean_inverse_factorial_bound w hna hj).trans (le_max_right _ _), ?_⟩
    refine le_trans ?_ (hmax _ _)
    have corollary_Q : 0 < w (2 : F) := w.pos (by norm_num)
    have hb1 : w (2 : F) ≤ 1 := by
      simpa using
        (IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna : w ((2 : ℕ) : F) ≤ 1)
    have hc0 : 0 < w (L.factorial : F) := w.pos (by exact_mod_cast Nat.factorial_ne_zero L)
    rw [hN, map_inv₀, map_inv₀, map_mul, map_pow, map_pow]
    rcases le_or_gt (w (L.factorial : F))⁻¹ 1 with h | h
    · rw [max_eq_left h, one_pow]
      exact le_max_left _ _
    · rw [max_eq_right h.le, inv_pow]
      refine le_trans ?_ (le_max_right _ _)
      refine inv_anti₀ (by positivity) ?_
      calc w (2 : F) ^ l * w (L.factorial : F) ^ l ≤ 1 * w (L.factorial : F) ^ l :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ corollary_Q.le hb1) (by positivity)
        _ = w (L.factorial : F) ^ l := one_mul _
  · refine ⟨2, by norm_num, Or.inr le_rfl, fun j _ => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · have h1 : (1 : ℝ) ≤ w (j : F) := le_trans (by exact_mod_cast hj0) (gauss_theta_result j)
        rw [map_inv₀]
        exact (inv_le_one_of_one_le₀ h1).trans (by norm_num)
    · refine le_trans ?_ (le_trans (le_max_right 1 _)
        (le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) (le_max_left _ _)))
      refine le_trans ?_ (gauss_theta_result _)
      have : 2 ^ l ≤ 2 ^ l * L.factorial ^ l :=
        Nat.le_mul_of_pos_right _ (pow_pos (Nat.factorial_pos L) l)
      exact_mod_cast this

end valuation_height_bounds_4.heights_valuations_kahler

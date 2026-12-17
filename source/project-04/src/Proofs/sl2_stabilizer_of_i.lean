module
public import Proofs.weierstrass_eisenstein_invariants

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma sl2z_fixes_i_iff_diagonal_condition (g : SL(2, ℤ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0 := by
  have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have hden : ((g 1 0 : ℂ) * Complex.I + (g 1 1 : ℂ)) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Fin.isValue, add_re, mul_re, intCast_re, Complex.I_re, mul_zero, intCast_im,
      Complex.I_im, mul_one, sub_self, zero_add, zero_re, Int.cast_eq_zero, add_im, mul_im,
      add_zero, zero_im] at h1 h2
    rw [h1, h2] at det_bound_divisibility
    simp at det_bound_divisibility
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_I]
  simp only [eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff hden, Complex.ext_iff]
  simp only [Fin.isValue, add_re, mul_re, intCast_re, Complex.I_re, mul_zero, intCast_im,
    Complex.I_im, mul_one, sub_self, zero_add, zero_mul, add_im, mul_im, add_zero, one_mul,
    zero_sub, Int.cast_inj]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by exact_mod_cast h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h2, h1⟩

private lemma sl2z_fixes_i_iff_finite_set (g : SL(2, ℤ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ↔
      g ∈ ({1, -1, ModularGroup.S, -ModularGroup.S} : Finset SL(2, ℤ)) := by
  classical
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨block_sign_matrix, hbc⟩ := (sl2z_fixes_i_iff_diagonal_condition g).1 h
    have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.det_coe
    rw [← block_sign_matrix, hbc] at det_bound_divisibility
    have imaginary_part_inequality : g 0 0 ≤ 1 := by nlinarith [sq_nonneg (g 1 0)]
    have main_implication_one_holds_number_theoretic_transfer : -1 ≤ g 0 0 := by nlinarith [sq_nonneg (g 1 0)]
    have hc1 : g 1 0 ≤ 1 := by nlinarith [sq_nonneg (g 0 0)]
    have norm_inv_two_complex_le_one : -1 ≤ g 1 0 := by nlinarith [sq_nonneg (g 0 0)]
    have group_morphism_eq_of_hom_eq : ∀ M : SL(2, ℤ), M 0 0 = g 0 0 → M 0 1 = g 0 1 → M 1 0 = g 1 0 →
        M 1 1 = g 1 1 → g = M := by
      intro M h_val_bound_13 height_zero_one_bound eval_sum_result hd_one_one
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_val_bound_13, height_zero_one_bound, eval_sum_result, hd_one_one]
    interval_cases hA : g 0 0 <;> interval_cases hC : g 1 0 <;> simp at det_bound_divisibility
    · exact Or.inr (Or.inl (group_morphism_eq_of_hom_eq _ (by simp) (by simp [hbc]) (by simp) (by simp [← block_sign_matrix])))
    · exact Or.inr (Or.inr (Or.inr (group_morphism_eq_of_hom_eq _ (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, hbc]) (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, ← block_sign_matrix]))))
    · exact Or.inr (Or.inr (Or.inl (group_morphism_eq_of_hom_eq _ (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, hbc]) (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, ← block_sign_matrix]))))
    · exact Or.inl (group_morphism_eq_of_hom_eq _ (by simp) (by simp [hbc]) (by simp) (by simp [← block_sign_matrix]))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_smul _ _
    · rw [ModularGroup.SL_neg_smul, one_smul]
    · rw [sl2z_fixes_i_iff_diagonal_condition, ModularGroup.coe_S]; simp
    · rw [ModularGroup.SL_neg_smul, sl2z_fixes_i_iff_diagonal_condition, ModularGroup.coe_S]; simp

theorem card_stabilizer_of_i_is_four :
    Nat.card {g : SL(2, ℤ) // g • UpperHalfPlane.I = UpperHalfPlane.I} = 4 := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight sl2z_fixes_i_iff_finite_set), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  decide

end valuation_height_bounds_4

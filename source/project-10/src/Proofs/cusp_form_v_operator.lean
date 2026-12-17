module
public import Proofs.diag_matrix_gl2

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
private lemma matrix_det_positive (p : ℕ) [NeZero p] : 0 < (diag_matrix_gl2 p).det.val := by
  simp [Matrix.GeneralLinearGroup.val_det_apply, diag_matrix_eq_one_p, Matrix.det_fin_two, NeZero.pos]

private lemma scaled_translate_formula (p : ℕ) [NeZero p] (j : ℕ) (τ : ℍ) :
    ((diag_matrix_gl2 p • ((ModularGroup.T ^ j) • τ) : ℍ) : ℂ) = (τ + j) / p := by
  have h := ModularGroup.coe_T_zpow_smul_eq (z := τ) (n := (j : ℤ))
  rw [zpow_natCast] at h
  rw [coe_smul_of_det_pos (matrix_det_positive p), h]
  simp [num, denom, diag_matrix_eq_one_p]

private lemma slash_v_operator_t_power_eval (f : ℍ → ℂ) (p : ℕ) [NeZero p] (j : ℕ) (τ : ℍ) :
    ((f ∣[(2 : ℤ)] diag_matrix_gl2 p) ∣[(2 : ℤ)] (ModularGroup.T ^ j)) τ =
      f (diag_matrix_gl2 p • ((ModularGroup.T ^ j) • τ)) / p := by
  rw [← zpow_natCast, ModularForm.SL_slash_apply, ModularForm.slash_apply]
  generalize f _ = c
  have h_moller : ∀ z : ℂ, denom ((ModularGroup.T ^ (j : ℤ) : SL(2, ℤ)) : GL (Fin 2) ℝ) z = 1 := by
    intro z
    simp only [denom, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe,
      RingHom.mapMatrix_apply, Matrix.map_apply, ModularGroup.coe_T_zpow]
    simp
  rw [h_moller]
  simp [σ, Nat.pos_of_neZero p, denom, diag_matrix_eq_one_p, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.det_fin_two]
  field_simp

theorem cusp_form_v_operator_sum_zero {M p : ℕ} [NeZero p] (hp : p.Prime)
    (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : coeffs_match_qexpansion f a) (ha : ∀ n, a (p * n) = 0) :
    ∑ j ∈ Finset.range p, (⇑f ∣[(2 : ℤ)] diag_matrix_gl2 p) ∣[(2 : ℤ)] (ModularGroup.T ^ j) = 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem]
    · exact AddSubgroup.mem_zmultiples 1
    · rw [Gamma0_mem]
      simp [ModularGroup.T]
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ => ((a n : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (f τ) := by
    intro τ
    convert ModularForm.hasSum_qExpansion f one_pos hΓ τ using 3 with n
    exact (hf n).symm
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / p) with hζ
  have h_rank_bound_3 : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  funext τ
  rw [Finset.sum_apply, Pi.zero_apply]
  simp_rw [slash_v_operator_t_power_eval]
  rw [← Finset.sum_div, div_eq_zero_iff, or_iff_left hp0]
  set e : ℂ := Complex.exp (2 * π * Complex.I * τ / p) with he
  have hq : ∀ j : ℕ, Function.Periodic.qParam 1
      ((diag_matrix_gl2 p • ((ModularGroup.T ^ j) • τ) : ℍ) : ℂ) = e * ζ ^ j := by
    intro j
    rw [scaled_translate_formula, Function.Periodic.qParam, he, hζ, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  have log_height_bound : ∀ n : ℕ, ∑ j ∈ Finset.range p,
      ((a n : ℤ) : ℂ) * Function.Periodic.qParam 1 ((diag_matrix_gl2 p • ((ModularGroup.T ^ j) • τ) : ℍ) : ℂ) ^ n
      = 0 := by
    intro n
    by_cases hn : p ∣ n
    · obtain ⟨m, rfl⟩ := hn
      simp [ha m]
    · have hcop : n.Coprime p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn))
      have zeta_norm_one : IsPrimitiveRoot (ζ ^ n) p := h_rank_bound_3.pow_of_coprime n hcop
      simp_rw [hq, mul_pow, ← pow_mul, mul_comm _ n, pow_mul, ← Finset.mul_sum]
      rw [zeta_norm_one.geom_sum_eq_zero hp.one_lt, mul_zero, mul_zero]
  have H := hasSum_sum (s := Finset.range p) (fun j _ => hsum (diag_matrix_gl2 p • ((ModularGroup.T ^ j) • τ)))
  simp_rw [log_height_bound] at H
  exact (hasSum_zero.unique H).symm

end valuation_height_bounds_4

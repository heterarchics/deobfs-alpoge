module
public import Proofs.j_invariant_torsion_2

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}

private lemma complex_linear_independence_of_tau {τ : ℍ} {a b a' b' : ℤ}
    (h : (a : ℂ) + b * τ = a' + b' * τ) : a = a' ∧ b = b' := by
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, coe_re, coe_im, zero_mul, add_zero, zero_add, sub_zero] at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
  have hb : (b : ℝ) = b' := mul_right_cancel₀ τ.im_pos.ne' hasFDeriv_im_of_hasDerivAt
  have ha : (a : ℝ) = a' := by rw [hb] at hasFDeriv_re_of_hasDerivAt; linarith
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

private lemma matrix_entry_nonzero_j_invariant_torsion_2 (hX : perm_preserves_agreement_sets X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h0
  obtain ⟨hd, hc⟩ := complex_linear_independence_of_tau (τ := τ₁) (a := X 1 1) (b := X 1 0) (a' := 0) (b' := 0)
    (by push_cast; linear_combination h0)
  have det_bound_divisibility := hX.1
  rw [Matrix.det_fin_two, hd, hc] at det_bound_divisibility
  simp at det_bound_divisibility

private lemma expansion_j_invariant_torsion (hX : perm_preserves_agreement_sets X τ₁ τ₂) :
    determinant_over_linear_form X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [determinant_over_linear_form, div_eq_iff (matrix_entry_nonzero_j_invariant_torsion_2 hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma times_tau_expansion (hX : perm_preserves_agreement_sets X τ₁ τ₂) :
    determinant_over_linear_form X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [determinant_over_linear_form, div_mul_eq_mul_div, div_eq_iff (matrix_entry_nonzero_j_invariant_torsion_2 hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem existence_of_matrix_for_target {τ₁ τ₂ : ℍ} {β : ℂ}
    (hβ : β ∈ annihilator_set (period_pair_from_tau τ₁) (period_pair_from_tau τ₂)) (beta_ne_zero_2 : β ≠ 0) :
    ∃ X, perm_preserves_agreement_sets X τ₁ τ₂ ∧ determinant_over_linear_form X τ₁ = β := by
  obtain ⟨m, n, h₁⟩ := PeriodPair.mem_lattice.1 (hβ 1 (period_pair_from_tau τ₁).ω₁_mem_lattice)
  obtain ⟨m', n', h₂⟩ := PeriodPair.mem_lattice.1 (hβ _ (period_pair_from_tau τ₁).ω₂_mem_lattice)
  simp only [period_pair_from_tau, mul_one] at h₁ h₂
  have det_bound_divisibility : ((n' : ℂ) - n * τ₁) * β = m * n' - m' * n := by
    linear_combination (-(n' : ℂ)) * h₁ + (n : ℂ) * h₂
  have h_apply_3 : (m : ℂ) * τ₁ - m' = ((n' : ℂ) - n * τ₁) * τ₂ := by
    linear_combination (τ₁ : ℂ) * h₁ - h₂
  have hw : (n' : ℂ) - n * τ₁ ≠ 0 := by
    intro h0
    obtain ⟨hn', hn⟩ := complex_linear_independence_of_tau (τ := τ₁) (a := n') (b := -n) (a' := 0) (b' := 0)
      (by push_cast; linear_combination h0)
    have quadratic_form_real_part_nonnegativity : n = 0 := by omega
    subst quadratic_form_real_part_nonnegativity hn'
    obtain ⟨-, hm⟩ := complex_linear_independence_of_tau (τ := τ₁) (a := m') (b := 0) (a' := 0) (b' := m)
      (by push_cast at h₁ h₂ ⊢; linear_combination h₂ - (τ₁ : ℂ) * h₁)
    subst hm
    exact beta_ne_zero_2 (by rw [← h₁]; simp)
  have hpos : 0 < ((n' : ℝ) - n * τ₁.re) ^ 2 + (n * τ₁.im) ^ 2 := by
    have h := Complex.normSq_pos.2 hw
    rw [Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_sub] at h
    nlinarith
  have finrank_eq_2 : ((m : ℝ) * n' - m' * n) * τ₁.im =
      τ₂.im * (((n' : ℝ) - n * τ₁.re) ^ 2 + (n * τ₁.im) ^ 2) := by
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h_apply_3
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h_apply_3
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_sub] at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
    linear_combination ((n' : ℝ) - n * τ₁.re) * hasFDeriv_im_of_hasDerivAt + (n * τ₁.im) * hasFDeriv_re_of_hasDerivAt
  have det_pos_2 : (0 : ℝ) < m * n' - m' * n :=
    pos_of_mul_pos_left (finrank_eq_2 ▸ mul_pos τ₂.im_pos hpos) τ₁.im_pos.le
  refine ⟨!![m, -m'; -n, n'], ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two_of]
    have : (0 : ℤ) < m * n' - m' * n := by exact_mod_cast det_pos_2
    linarith
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination h_apply_3
  · rw [determinant_over_linear_form, div_eq_iff, Matrix.det_fin_two_of]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination -det_bound_divisibility
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      contrapose! hw
      linear_combination hw

theorem matrix_uniqueness_by {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : perm_preserves_agreement_sets X τ₁ τ₂)
    (hX' : perm_preserves_agreement_sets X' τ₁ τ₂) (h : determinant_over_linear_form X τ₁ = determinant_over_linear_form X' τ₁) : X = X' := by
  have h₁ : (X 0 0 : ℂ) - X 1 0 * τ₂ = X' 0 0 - X' 1 0 * τ₂ := by
    rw [← expansion_j_invariant_torsion hX, ← expansion_j_invariant_torsion hX', h]
  have h₂ : (X 1 1 : ℂ) * τ₂ - X 0 1 = X' 1 1 * τ₂ - X' 0 1 := by
    rw [← times_tau_expansion hX, ← times_tau_expansion hX', h]
  obtain ⟨ha, hc⟩ := complex_linear_independence_of_tau (τ := τ₂) (a := X 0 0) (b := -X 1 0) (a' := X' 0 0)
    (b' := -X' 1 0) (by push_cast; linear_combination h₁)
  obtain ⟨hb, hd⟩ := complex_linear_independence_of_tau (τ := τ₂) (a := -X 0 1) (b := X 1 1) (a' := -X' 0 1)
    (b' := X' 1 1) (by push_cast; linear_combination h₂)
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · simpa using hb
  · simpa using hc
  · exact hd

end valuation_height_bounds_4.entropy_structure

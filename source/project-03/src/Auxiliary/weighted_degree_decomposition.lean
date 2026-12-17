module
public import Auxiliary.mv_poly_weight_bounds

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

namespace column_truncation_submodule

theorem weighted_total_degree_one_weighted_degree_hilbert_decomposition_2 (w : σ → ℕ) : weightedTotalDegree w (1 : MvPolynomial σ k) = 0 :=
  Nat.le_zero.1 ((weighted_total_degree_le_iff 0 _).1 (by simpa using (mv_polynomial_weight_bounded.C (w := w) 0 (1 : k))))

theorem weighted_total_degree_pow_weighted_degree_hilbert_decomposition_2 (w : σ → ℕ) {F : MvPolynomial σ k} (hF : F ≠ 0) (a : ℕ) :
    weightedTotalDegree w (F ^ a) = a * weightedTotalDegree w F := by
  induction a with
  | zero =>
    rw [pow_zero, zero_mul, weighted_total_degree_one_weighted_degree_hilbert_decomposition_2]
  | succ n ih => rw [pow_succ, weighted_total_degree_mul_valuation_weight_filtration_2 (pow_ne_zero _ hF) hF, ih]; ring

theorem gen (w : σ → ℕ) {s : ℕ} (hs : 0 < s) (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ P = U * P₁ ∧ U ∣ H ^ r ∧
      s * weightedTotalDegree w H ≤ 2 * weightedTotalDegree w U ∧
      ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  induction P using (wellFounded_dvdNotUnit (α := MvPolynomial σ k)).induction with
  | _ P ih =>
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → 2 * a < s
  · exact ⟨1, 1, P, 0, one_ne_zero, (one_mul P).symm, dvd_refl _, by simp only [weighted_total_degree_one_weighted_degree_hilbert_decomposition_2]; omega, cubic_diophantine_bound_for_helper_fn⟩
  push Not at cubic_diophantine_bound_for_helper_fn
  obtain ⟨F, a, hF, ⟨Q, hQ⟩, ha⟩ := cubic_diophantine_bound_for_helper_fn
  have imaginary_part_inequality : a ≠ 0 := by omega
  have f_pow_ne_zero : F ^ a ≠ 0 := pow_ne_zero _ hF.ne_zero
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hQ; exact hP hQ
  have hlt : DvdNotUnit Q P :=
    ⟨h_log_height_nonneg_2, F ^ a, fun hu => hF.not_isUnit ((isUnit_pow_iff imaginary_part_inequality).1 hu), by rw [hQ, mul_comm]⟩
  obtain ⟨H', U', P₁, r', h_apply_10, hQe, hU', total_coeff_degree, h_prod_bound_2⟩ := ih Q hlt h_log_height_nonneg_2
  have coeff_zero_eq : U' ≠ 0 := left_ne_zero_of_mul (hQe ▸ h_log_height_nonneg_2)
  refine ⟨F * H', F ^ a * U', P₁, a + r', mul_ne_zero hF.ne_zero h_apply_10, by rw [hQ, hQe, mul_assoc],
    ?_, ?_, h_prod_bound_2⟩
  · rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (hU'.trans (pow_dvd_pow _ (by omega)))
  · rw [weighted_total_degree_mul_valuation_weight_filtration_2 hF.ne_zero h_apply_10, weighted_total_degree_mul_valuation_weight_filtration_2 f_pow_ne_zero coeff_zero_eq, weighted_total_degree_pow_weighted_degree_hilbert_decomposition_2 w hF.ne_zero]
    have h1 := Nat.mul_le_mul_right (weightedTotalDegree w F) ha
    nlinarith

end column_truncation_submodule

theorem split (w : σ → ℕ) {P : MvPolynomial σ k} {N s M : ℕ} (hP : P ≠ 0) (hN : mv_polynomial_weight_bounded w N P) (hs : 0 < s)
    (hM : N ≤ M * s) : ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ mv_polynomial_weight_bounded w (2 * M) H ∧ P = U * P₁ ∧
      U ∣ H ^ r ∧ ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  obtain ⟨H, U, P₁, r, hH, hPe, hU, total_coeff_degree, h_prod_bound_2⟩ := column_truncation_submodule.gen w hs P hP
  refine ⟨H, U, P₁, r, hH, ?_, hPe, hU, h_prod_bound_2⟩
  have h_bound_42 : U ≠ 0 := left_ne_zero_of_mul (hPe ▸ hP)
  have hP1 : P₁ ≠ 0 := right_ne_zero_of_mul (hPe ▸ hP)
  rw [weighted_total_degree_le_iff] at hN ⊢
  rw [hPe, weighted_total_degree_mul_valuation_weight_filtration_2 h_bound_42 hP1] at hN
  have h2 : s * weightedTotalDegree w H ≤ s * (2 * M) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hs

end valuation_weight_filtration

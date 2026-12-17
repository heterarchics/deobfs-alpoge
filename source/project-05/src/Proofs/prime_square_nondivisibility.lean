module
public import Proofs.squarefree_bezout_resultant

@[expose] public section

namespace valuation_height_bounds_4.residue_field_derivations

private lemma prime_square_not_divides_eval (F : MvPolynomial (Fin 0) ℤ) (hF : F ≠ 0) (H : ℕ)
    (hH : ∀ s, |F.coeff s| ≤ (H : ℤ)) (x : Fin 0 → ℤ) (p : ℕ) (hp : p.Prime) (p_le_h : H < p) :
    ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F := by
  intro hdvd
  have h_total_deg_zero : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc : F.coeff 0 ≠ 0 := by
    intro h0
    exact hF (by rw [h_total_deg_zero, h0, map_zero])
  rw [h_total_deg_zero, MvPolynomial.eval_C] at hdvd
  have hle : ((p : ℤ) ^ 2).natAbs ≤ (F.coeff 0).natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hc
  have h_card_mul_le : (F.coeff 0).natAbs ≤ H := by
    have := hH 0
    rw [Int.abs_eq_natAbs] at this
    omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpp : p ≤ p ^ 2 := by nlinarith
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hle
  omega

theorem alias_of_main_theorem_2 : multivariate_squarefree_base_case := by
  classical
  intro C F hF e H hsize a b X _ lo hi _
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have h_factorization_7 : count_large_square_divisor F (recursive_bound_with_b 0 e H a b) lo hi = 0 := by
    unfold count_large_square_divisor
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, hp, hpz, hdvd⟩
    exact prime_square_not_divides_eval F hF0 H hsize.2 x p hp (by simpa [recursive_bound_with_b] using hpz) hdvd
  rw [h_factorization_7, Nat.cast_zero]
  positivity

end valuation_height_bounds_4.residue_field_derivations

end

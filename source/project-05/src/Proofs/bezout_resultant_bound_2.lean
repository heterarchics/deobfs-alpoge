module
public import Proofs.squarefree_counting_bound

@[expose] public section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial

private lemma derivative_coeff_bound_local_density_root_counting (f : ℤ[X]) (H : ℕ) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ))
    (k : ℕ) : |(derivative f).coeff k| ≤ (((f.natDegree + 1) * H : ℕ) : ℤ) := by
  rw [coeff_derivative, abs_mul]
  by_cases hk : k + 1 ≤ f.natDegree
  · have h1 : |((k : ℤ) + 1)| ≤ (f.natDegree : ℤ) + 1 := by
      rw [abs_of_nonneg (by positivity)]
      omega
    push_cast
    calc |f.coeff (k + 1)| * |(k : ℤ) + 1| ≤ (H : ℤ) * ((f.natDegree : ℤ) + 1) :=
          mul_le_mul (hH _) h1 (abs_nonneg _) (by positivity)
      _ = ((f.natDegree : ℤ) + 1) * H := by ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [abs_zero, zero_mul]
    positivity

private lemma sylvester_entry_bound_local_density_root_counting (f : ℤ[X]) (H : ℕ) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ))
    (i j : Fin (f.natDegree + (derivative f).natDegree)) :
    |sylvester f (derivative f) f.natDegree (derivative f).natDegree i j| ≤
      (((f.natDegree + 1) * H : ℕ) : ℤ) := by
  have hf : ∀ k, |f.coeff k| ≤ (((f.natDegree + 1) * H : ℕ) : ℤ) := fun k =>
    (hH k).trans (by exact_mod_cast Nat.le_mul_of_pos_left H (Nat.succ_pos _))
  simp only [sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    rw [Fin.addCases_left]
    split_ifs
    · exact derivative_coeff_bound_local_density_root_counting f H hH _
    · simp only [abs_zero]
      positivity
  | right j₁ =>
    rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp only [abs_zero]
      positivity

private lemma separable_implies_nonzero_resultant (f : ℤ[X])
    (hf : (f.map (Int.castRingHom ℚ)).Separable) : resultant f (derivative f) ≠ 0 := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  intro h
  apply resultant_ne_zero _ _ hf
  rw [derivative_map, natDegree_map_eq_of_injective hinj,
    natDegree_map_eq_of_injective hinj, resultant_map_map, h, map_zero]

private lemma resultant_f_derivative_bound (f : ℤ[X]) (H : ℕ) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ))
    (hd : 0 < f.natDegree) :
    |resultant f (derivative f)| ≤ (bound_base_d_H f.natDegree H : ℤ) := by
  have hn : f.natDegree + (derivative f).natDegree ≤ 2 * f.natDegree + 1 := by
    have := natDegree_derivative_le f
    omega
  have one_le_h : 1 ≤ H := by
    have h2 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hd)
    have : (1 : ℤ) ≤ H := (Int.one_le_abs h2).trans (hH _)
    exact_mod_cast this
  have det_bound_divisibility := Matrix.det_le (abv := AbsoluteValue.abs) (sylvester_entry_bound_local_density_root_counting f H hH)
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at det_bound_divisibility
  refine det_bound_divisibility.trans ?_
  have key : (f.natDegree + (derivative f).natDegree).factorial *
      ((f.natDegree + 1) * H) ^ (f.natDegree + (derivative f).natDegree) ≤
      bound_base_d_H f.natDegree H := by
    unfold bound_base_d_H
    calc _ ≤ (2 * f.natDegree + 1) ^ (f.natDegree + (derivative f).natDegree) *
          ((f.natDegree + 1) * H) ^ (f.natDegree + (derivative f).natDegree) :=
          Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hn _))
      _ = ((2 * f.natDegree + 1) * ((f.natDegree + 1) * H)) ^
          (f.natDegree + (derivative f).natDegree) := (mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right
          (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) one_le_h)) hn
  exact_mod_cast key

theorem bezout_bound_main_theorem : bezout_bound_for_separable_polynomial := by
  intro f hf H hH
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  rcases Nat.eq_zero_or_pos f.natDegree with hd | hd
  · refine ⟨1, 0, f.coeff 0, ?_, ?_, ?_⟩
    · intro h
      apply rational_in_zmultiples_implies_zero
      rw [eq_C_of_natDegree_eq_zero hd, h, C_0]
    · rw [hd]
      simpa [bound_base_d_H] using hH 0
    · rw [one_mul, zero_mul, add_zero]
      exact eq_C_of_natDegree_eq_zero hd
  · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant f (derivative f) le_rfl le_rfl
      (Or.inl hd.ne')
    refine ⟨p, q, resultant f (derivative f), separable_implies_nonzero_resultant f hf,
      resultant_f_derivative_bound f H hH hd, ?_⟩
    rw [← hpq]
    ring

end valuation_height_bounds_4.residue_field_derivations

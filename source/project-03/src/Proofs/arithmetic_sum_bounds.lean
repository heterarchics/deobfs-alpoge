module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure

theorem arithmetic_series_sum_formula (c E T : ℕ) (h : c * T ≤ E) :
    2 * ((∑ j ∈ Finset.range (T + 1), (E - c * j) : ℕ) : ℤ) = (T + 1) * (2 * E - c * T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h' : c * T ≤ E := le_trans (Nat.mul_le_mul_left c (Nat.le_succ T)) h
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih h', Nat.cast_sub h]
    push_cast
    ring

theorem sum_vanishing_order_degree_bound (h_det_nonzero_2 : determinant_nonzero_weighted_homogeneity_frobenius_approximation) (h_divisibility_12 : divisibility_of_determinant) (h_det_bound_3 : weighted_homogeneous_det_bound_weighted_homogeneity_frobenius_approximation) (h_degrees_bound : sum_weighted_degrees_bound_weighted_homogeneity_frobenius_approximation_2) : sum_vanishing_bound := by
  intro p _ a b E T r h om δ i Q ha hb uniform_height_bound_for_large_k hQ total_coeff_degree h_cd_positive hiso hs h_lift_preserves_pair
  have hD := h_det_nonzero_2 p b T Q hb uniform_height_bound_for_large_k hQ total_coeff_degree h_cd_positive
  obtain ⟨w, w_exists_2, h_bound_62⟩ := h_det_bound_3 p a b E T Q hiso
  let S : Fin r → ℕ := fun s => ∑ j ∈ Finset.range (T + 1), (i s - p * j)
  let m : Fin r → ℕ := fun s => S s - T * (T + 1) / 2
  have hdvd : ∀ s, h s ^ m s ∣ (iteration_coefficient_matrix p b T Q).det := by
    intro s
    by_cases hc : T * (T + 1) / 2 ≤ S s
    · exact h_divisibility_12 p a b T (i s) (m s) (h s) (om s) Q (hs s).2.1 total_coeff_degree.le (hs s).2.2 (Nat.sub_add_cancel hc).le
    · have h0 : m s = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hc)
      rw [h0, pow_zero]
      exact one_dvd _
  have hwt := h_degrees_bound p a b w r (iteration_coefficient_matrix p b T Q).det h δ m ha hb hD w_exists_2 (fun s => ⟨(hs s).1, hdvd s⟩) h_lift_preserves_pair
  have hE : p * (a + b) * T ≤ E := by
    by_contra hlt
    have h0 := (hiso T).2 (not_le.mp hlt)
    rw [← total_coeff_degree] at h0
    exact hQ (Polynomial.leadingCoeff_eq_zero.mp h0)
  have hper : ∀ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1)) ≤
      2 * ((δ s * m s : ℕ) : ℤ) := by
    intro s
    have homogeneous_form_eval_diophantine_approximation_main_2 : T * (T + 1) / 2 * 2 = T * (T + 1) := Nat.div_two_mul_two_of_even (Nat.even_mul_succ_self T)
    have h1 : 2 * S s ≤ 2 * m s + T * (T + 1) := by
      show 2 * S s ≤ 2 * (S s - T * (T + 1) / 2) + T * (T + 1)
      generalize T * (T + 1) = K at homogeneous_form_eval_diophantine_approximation_main_2 ⊢
      omega
    have h2 : 2 * (S s : ℤ) ≤ 2 * (m s : ℤ) + T * (T + 1) := by exact_mod_cast h1
    have hS : ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) = ((S s : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
    rw [hS]
    push_cast
    have hδ : (0 : ℤ) ≤ δ s := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * (S s : ℤ) - T * (T + 1) ≤ 2 * (m s : ℤ) by linarith) hδ]
  calc ∑ s, (δ s : ℤ) * (2 * ∑ j ∈ Finset.range (T + 1), ((i s - p * j : ℕ) : ℤ) - T * (T + 1))
      ≤ ∑ s, 2 * ((δ s * m s : ℕ) : ℤ) := Finset.sum_le_sum fun s _ => hper s
    _ = 2 * ((∑ s, δ s * m s : ℕ) : ℤ) := by rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ 2 * (w : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 2 hwt
    _ ≤ 2 * ((∑ j ∈ Finset.range (T + 1), (E - p * (a + b) * j) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 h_bound_62
    _ = (T + 1) * (2 * E - p * (a + b) * T) := by
      rw [arithmetic_series_sum_formula _ _ _ hE]
      push_cast
      ring

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure

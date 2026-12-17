module
public import Proofs.power_values_separable_poly
public import Proofs.separable_discriminant_2

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial

private theorem square_satisfies_squarefree_predicate (n : ℤ) : squarefree_2 (n ^ 2) := fun _ hp hdvd =>
  pow_dvd_pow_of_dvd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd) 2

private theorem quadratic_recurrence_closed_form (x : ℕ → ℤ) (M : ℕ)
    (hx : ∀ i : ℕ, i + 2 < M → x (i + 2) ^ 2 - 2 * x (i + 1) ^ 2 + x i ^ 2 = 2) :
    ∀ i < M, x i ^ 2 = (i : ℤ) ^ 2 + (x 1 ^ 2 - x 0 ^ 2 - 1) * i + x 0 ^ 2
  | 0, _ => by ring
  | 1, _ => by push_cast; ring
  | i + 2, hi => by
    have h₀ := quadratic_recurrence_closed_form x M hx i (by omega)
    have h₁ := quadratic_recurrence_closed_form x M hx (i + 1) (by omega)
    push_cast at h₀ h₁ ⊢
    linear_combination hx i hi + 2 * h₁ - h₀

private theorem nonvanishing_implies_no_perfect_power_mod_M {G : ℕ → ℕ} (hG : nonvanishing_condition_algebraic_height_bounds_2 G) :
    no_perfect_power_values_mod_M_algebraic_height_bounds_2 G := by
  intro r hr f hfm hfd bilinear_form_sub_left house_pow_le_pow_house
  refine hG r f 1 hfm.isPrimitive (hfd ▸ hr) hfd.le
    ((separable_iff_nonzero_discriminant_valuation_height_bounds_5_3 f hfm).mp bilinear_form_sub_left) one_ne_zero (one_dvd _) fun i hi => ?_
  exact Or.inr fun p hp pm_intertwining_2 _ => house_pow_le_pow_house i hi p hp pm_intertwining_2

private theorem no_perfect_power_mod_M_implies_g2_property {G : ℕ → ℕ} (hG : no_perfect_power_values_mod_M_algebraic_height_bounds_2 G) :
    second_difference_two_implies_shifted_squares_algebraic_height_bounds_2 (G 2) := by
  intro M hM x hx
  have hsq := quadratic_recurrence_closed_form x M hx
  generalize x 1 ^ 2 - x 0 ^ 2 - 1 = a at hsq
  generalize x 0 ^ 2 = b at hsq
  have total_coeff_degree : (X ^ 2 + C a * X + C b : ℤ[X]).degree = 2 := by compute_degree!
  have hmonic : (X ^ 2 + C a * X + C b : ℤ[X]).Monic := by monicity!
  have hdisc : (X ^ 2 + C a * X + C b : ℤ[X]).discr = 0 := by
    by_contra h
    refine hG 2 one_le_two _ hmonic (natDegree_eq_of_degree_eq_some total_coeff_degree)
      ((separable_iff_nonzero_discriminant_valuation_height_bounds_5_3 _ hmonic).2 h) fun i hi => ?_
    have := hsq i (by omega)
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    rw [show (i : ℤ) ^ 2 + a * i + b = x i ^ 2 by linear_combination -this]
    exact square_satisfies_squarefree_predicate _
  rw [discr_of_degree_eq_two total_coeff_degree] at hdisc
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hdisc
  norm_num at hdisc
  obtain ⟨c, rfl⟩ : Even a :=
    (Int.even_pow' two_ne_zero).mp ⟨2 * b, by linear_combination hdisc⟩
  have hb : b = c ^ 2 :=
    mul_left_cancel₀ (four_ne_zero (α := ℤ)) (by linear_combination -hdisc)
  exact ⟨c, fun i hi => by rw [hsq i hi, hb]; ring⟩

theorem consequence_pair_one : consequence_pair_1 := fun _ hG =>
  have hP := nonvanishing_implies_no_perfect_power_mod_M hG
  ⟨hP, no_perfect_power_mod_M_implies_g2_property hP⟩

end valuation_height_bounds_4.algebraic_height_bounds

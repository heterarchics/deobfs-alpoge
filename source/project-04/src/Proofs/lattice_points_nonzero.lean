module
public import Proofs.p_adic_lattice_points

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds

namespace rational_denominator_nonunit

lemma rational_denominator_not_one {p : ℕ} (hp : p % 2 = 1) (v : ℕ) :
    ((1 / 2 + v / p : ℚ)).den ≠ 1 := by
  intro h
  have hp0 : (p : ℚ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  have e := Rat.coe_int_num_of_den_eq_one h
  set n := (1 / 2 + v / p : ℚ).num
  have e2 : (2 * p * n : ℚ) = p + 2 * v := by
    rw [e]; field_simp
  have eval_rename_sum_inr_eq_aeval_map : (2 * p * n : ℤ) = p + 2 * v := by exact_mod_cast e2
  have bounded_rational_projection_with_lifting_main_implication_chains : 2 * ((p : ℤ) * n) = p + 2 * v := by rw [← eval_rename_sum_inr_eq_aeval_map]; ring
  generalize (p : ℤ) * n = k at bounded_rational_projection_with_lifting_main_implication_chains
  omega

end rational_denominator_nonunit

open rational_denominator_nonunit in
theorem nonzero_lattice_points_holds : rational_denominator_nonunit := by
  intro p hprime Λ a hp3
  have hp : p % 2 = 1 := by
    rcases hprime.out.eq_two_or_odd with h | h
    · omega
    · exact h
  have hp0 : (p : ℂ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  constructor
  · intro hmem
    have e : sum_of_two_lattice_shifts Λ ![1, 0] a =
        (((1 / 2 + (a 0).val / p : ℚ)) : ℂ) * Λ.ω₁ + (((a 1).val / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp only [sum_of_two_lattice_shifts, combined_index_map]
      push_cast
      simp [ZMod.val_one]
      field_simp
      ring
    rw [e, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hmem
    exact rational_denominator_not_one hp _ hmem.1
  · intro hmem
    have e : sum_of_two_lattice_shifts Λ ![0, 1] a =
        ((((a 0).val / p : ℚ)) : ℂ) * Λ.ω₁ + ((1 / 2 + (a 1).val / p : ℚ) : ℂ) * Λ.ω₂ := by
      simp only [sum_of_two_lattice_shifts, combined_index_map]
      push_cast
      simp [ZMod.val_one]
      field_simp
      ring
    rw [e, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice] at hmem
    exact rational_denominator_not_one hp _ hmem.2

end valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds

import Proofs.tower_growth_lattice_bound

namespace bounded_height_framework_2.witt_vector_valuation_filtration

namespace iterated_growth_monotone

theorem bound_monotone_in_L (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    iterated_growth_function_algebraic_height_bounds_5 d n L ≤ iterated_growth_function_algebraic_height_bounds_5 d n L' := by
  unfold iterated_growth_function_algebraic_height_bounds_5 explicit_constant_formula_witt_vector_valuation_filtration_3
  gcongr

end iterated_growth_monotone

theorem def_total_weight : iterated_growth_monotone := by
  intro d n s
  induction s with
  | zero => intro L; simp [max_exponent]
  | succ s ih =>
    intro L
    have hL : L + step_increment_witt_vector_valuation_filtration_3 d + s * step_increment_witt_vector_valuation_filtration_3 d = L + (s + 1) * step_increment_witt_vector_valuation_filtration_3 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (iterated_growth_monotone.bound_monotone_in_L d n (by omega))
    · simpa [hL] using ih (L + step_increment_witt_vector_valuation_filtration_3 d)

end bounded_height_framework_2.witt_vector_valuation_filtration

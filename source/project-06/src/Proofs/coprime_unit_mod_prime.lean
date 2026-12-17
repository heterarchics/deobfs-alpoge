import Proofs.coprime_unit_mod_p

namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant

theorem coprime_implies_unit_mod_p_diophantine_approximation_main_9_2 : coprime_implies_unit_mod_p_diophantine_approximation_main_9_3 := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4

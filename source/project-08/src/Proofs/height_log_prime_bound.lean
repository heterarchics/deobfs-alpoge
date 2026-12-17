module
public import Proofs.galois_torsion_height
public import Proofs.valuation_height_bounds_5

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 IsDedekindDomain NumberField Real

theorem height_bound_by_log_p_holds : height_bound_by_log_p := by
  intro F _ _ x p hp log_height_division_bound
  refine valuation_height_bounds_6.height_bound_with_prime_power x hp.one_lt.le fun w hw hwp => log_height_division_bound w hwp ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hw
  have h := (bounded_height_framework.height_valuation_decomposition.valuation_le_iff_val_ge_zero_height_valuation_decomposition_3 F w x hx).1
  by_contra hneg
  exact (not_le.mpr hw) (h.mpr (not_lt.mp hneg))

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

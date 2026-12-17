module

public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

open Classical in
theorem coset_complement_implies_tate_curve_group_closed : coset_complement_implies_tate_curve_closure := by
  intro bound_add_diophantine_approximation_bounds_7 p _ W _
  have neg_mem (P) (hP : P ∈ non_nonsingular_reduction_points W) : -P ∈ non_nonsingular_reduction_points W := by
    by_contra h
    exact bound_add_diophantine_approximation_bounds_7 p W (-P) P h hP (by simpa using zero_in_set_valuation_height_bounds_5 W)
  let H : AddSubgroup (W.baseChange ℚ_[p]).toAffine.Point :=
    { carrier := non_nonsingular_reduction_points W
      zero_mem' := zero_in_set_valuation_height_bounds_5 W
      add_mem' := fun {P Q} hP hQ ↦ by
        by_contra h
        exact bound_add_diophantine_approximation_bounds_7 p W _ _ h (neg_mem Q hQ) (by simpa using hP)
      neg_mem' := fun {P} hP ↦ neg_mem P hP }
  exact congrArg SetLike.coe (AddSubgroup.closure_eq H)

end valuation_height_bounds_4

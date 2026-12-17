module
public import Proofs.proj_scheme_function_field

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

theorem projective_scheme_covered_by_two_chambers : proj_covered_by_two_chambers := by
  intro x
  by_contra! h
  simp only [Proj.mem_basicOpen, not_not] at h
  apply x.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro i hi p hp
  have h_deformation : Ideal.span (X '' Set.univ) ≤ x.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨j, -, rfl⟩
    fin_cases j
    exacts [h.1, h.2]
  refine h_deformation (mem_ideal_span_X_image.2 fun m hm => ?_)
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra! cubic_diophantine_bound_for_helper_fn
    have hm0 : m = 0 := Finsupp.ext cubic_diophantine_bound_for_helper_fn
    have := (mem_homogeneousSubmodule i p).1 hp (mem_support_iff.1 hm)
    simp [hm0] at this
    omega
  exact ⟨j, Set.mem_univ _, hj⟩

end bounded_height_framework.V.extended_scheme_height_properties

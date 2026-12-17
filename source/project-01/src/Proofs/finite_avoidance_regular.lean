module
public import Proofs.associated_prime_height_one

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

theorem finite_avoidance_regular_element_holds : finite_avoidance_regular_element := by
  intro k A M _ _ _ _ _ _ _ V hV
  classical
  refine ⟨(associatedPrimes.finite A M).toFinset.image fun P ↦ V ⊓ P.restrictScalars k, ?_, ?_⟩
  · simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    rintro _ ⟨P, hP, rfl⟩ hle
    exact hV P hP fun x hx ↦ (hle hx).2
  · intro c hc hF
    by_contra h
    have hmem : c ∈ ⋃ P ∈ associatedPrimes A M, (P : Set A) := by
      rw [biUnion_associatedPrimes_eq_compl_regular A M]
      exact h
    obtain ⟨P, hP, next_witness⟩ := Set.mem_iUnion₂.mp hmem
    exact hF _ (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hP)) ⟨hc, next_witness⟩

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

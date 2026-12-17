module
public import Proofs.polynomial_reduction_system

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

theorem minimal_prime_avoids_constants_gaussian_theta_transformations_2 : minimal_prime_avoids_constants_gaussian_theta_transformations_3 := by
  intro n I hI
  let M : Submonoid (MvPolynomial (Fin n) ℤ) :=
    (nonZeroDivisors ℤ).map (C : ℤ →+* MvPolynomial (Fin n) ℤ)
  have hdisj : Disjoint (I : Set (MvPolynomial (Fin n) ℤ)) M := by
    rw [Set.disjoint_left]
    intro x hx h_extra_56
    obtain ⟨c, hc, rfl⟩ := Submonoid.mem_map.mp h_extra_56
    exact nonZeroDivisors.ne_zero hc (hI c hx)
  obtain ⟨Q, hQ, hIQ, le_maximal⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (J := Q) hIQ
  refine ⟨P, hP, fun c hc => ?_⟩
  by_contra h
  exact Set.disjoint_left.mp le_maximal (hPQ hc)
    (Submonoid.mem_map.mpr ⟨c, mem_nonZeroDivisors_of_ne_zero h, rfl⟩)

end bounded_height_framework_2.gaussian_theta_transformations
